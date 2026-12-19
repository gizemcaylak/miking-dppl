// PosetSMC (Bouchard-Cote, Sankararaman & Jordan 2012), run on our model.
//
// This is the authors' LAZYSMC pipeline from ev.ex.InferenceExperiments (2012
// release, rna-simple-classes.jar), called directly so that we can read the
// estimate of log Z that ParticleFilter accumulates but the CLI never prints.
// Two parts are swapped so that the target is the CorePPL coalescent-original
// model rather than the authors' K2P + Kingman one:
//
//   * the CTMC is JC69 with the rate matrix of helper/buildTree.mc
//     (diagonal -1, off-diagonal 1/3), instead of K2P;
//   * the waiting-time prior and proposal are Exponential(10) increments,
//     instead of Kingman's Exponential(C(k, 2)).
//
// With --native both stay as the authors had them.
//
// Built and run by ../run_posetsmc.py:
//   java -cp CLASSES:rna-simple-classes.jar PosetSMC ALIGNMENT.msf N SEED PARTICLES_OUT [--native] [--warmup K]
// Prints `logz <value>` and `wall_s <value>`; writes `weight<TAB>newick` per particle.
// The jar reads RNA, so the alignment must use U, not T.

import java.io.File;
import java.io.PrintWriter;
import java.lang.reflect.Field;
import java.util.Random;

import pty.RootedTree;
import pty.io.Dataset;
import pty.smc.LazyPCS;
import pty.smc.LazyPriorPrior;
import pty.smc.ParticleFilter;
import pty.smc.PartialCoalescentState;
import pty.smc.models.CTMC;

public class PosetSMC {
  static final double RATE = 10.0;

  // Exponential(RATE) age increment, the same for every number of roots.
  static class ExpDelta implements LazyPriorPrior.DeltaDistribution {
    public double deltaLogDensity(PartialCoalescentState s, double t) {
      return Math.log(RATE) - RATE * t;
    }
    public double sampleDelta(PartialCoalescentState s, Random rand) {
      return -Math.log(1.0 - rand.nextDouble()) / RATE;
    }
  }

  static void set(Object o, String name, Object v) throws Exception {
    Field f = o.getClass().getDeclaredField(name);
    f.setAccessible(true);
    f.set(o, v);
  }

  // The jar's leaf log-likelihood (FastDiscreteModelCalculator.initLogLikelihood) is
  // sum_c obs_c log pi_c per site, which is right only for a one-hot site: an ambiguous
  // site (obs = 1 1 1 1) gets 4 log(1/4) instead of log sum_c pi_c = 0. The error is
  // the same for every tree that contains the leaf, so it shifts log Z by 4 log 4 per
  // ambiguous cell (166.4 nats on primates) and moves weight onto the merge that first
  // absorbs the leaf. Replace it with log sum_c pi_c obs_c, reading obs back from the
  // leaf message, which is pi * obs normalised (so obs_c = 1 exactly where it is > 0).
  static void fixLeafLikelihoods(PartialCoalescentState s, CTMC ctmc) throws Exception {
    double[] pi = ctmc.getInitialDistribution(0);
    for (int i = 0; i < s.nRoots(); i++) {
      Object calc = s.getLikelihoodModelCalculator(i);
      Field fc = calc.getClass().getDeclaredField("cache");
      fc.setAccessible(true);
      double ll = 0;
      for (double[] site : (double[][]) fc.get(calc)) {
        double p = 0;
        for (int c = 0; c < site.length; c++) if (site[c] > 0) p += pi[c];
        ll += Math.log(p);
      }
      set(calc, "logLikelihood", ll);
    }
  }

  // One full PosetSMC run. Writes `weight<TAB>newick` per particle to outPath
  // (skipped when outPath is null) and returns the log Z estimate.
  static double runOnce(File data, int n, long seed, boolean ourModel, String outPath)
      throws Exception {
    ParticleFilter<LazyPCS> pf = new ParticleFilter<LazyPCS>();
    pf.N = n;
    pf.nThreads = 1;
    pf.resampleLastRound = false;      // as LAZYSMC with useSimple
    pf.rand = new Random(seed);
    pf.verbose = false;

    Dataset ds = Dataset.DatasetUtils.fromAlignment(data, ma.SequenceType.RNA);
    CTMC ctmc;
    if (ourModel) {
      double o = 1.0 / 3.0;
      double[][] q = {{-1, o, o, o}, {o, -1, o, o}, {o, o, -1, o}, {o, o, o, -1}};
      ctmc = new CTMC.SimpleCTMC(q, ds.nSites());
    } else {
      ctmc = CTMC.SimpleCTMC.dnaCTMC(ds.nSites());
    }
    PartialCoalescentState init = PartialCoalescentState.initFastState(false, ds, ctmc);
    fixLeafLikelihoods(init, ctmc);
    LazyPriorPrior kernel = new LazyPriorPrior(init);
    if (ourModel) {
      ExpDelta d = new ExpDelta();     // prior = proposal, so the weight is the likelihood ratio
      set(kernel, "q", d);
      set(kernel, "prior", d);
    }

    ParticleFilter.StoreProcessor<LazyPCS> store = new ParticleFilter.StoreProcessor<LazyPCS>();
    pf.sample(kernel, store);
    double logz = pf.estimateNormalizer();
    if (outPath != null) {
      try (PrintWriter out = new PrintWriter(outPath)) {
        for (int i = 0; i < store.ws.size(); i++) {
          RootedTree t = store.particles.get(i).getState().getFullCoalescentState();
          out.println(store.ws.get(i) + "\t" + RootedTree.Util.toNewick(t));
        }
      }
    }
    return logz;
  }

  // Optional trailing flags: --native (the authors' K2P + Kingman model) and
  // --warmup K (first run K particles with another seed in this same JVM and
  // discard them, so the JIT has compiled the hot code before the timed run).
  // The timed run covers loading the alignment, inference and writing the
  // particles -- what the CorePPL timing covers, minus its native start-up.
  public static void main(String[] args) throws Exception {
    File data = new File(args[0]);
    int n = Integer.parseInt(args[1]);
    long seed = Long.parseLong(args[2]);
    boolean ourModel = true;
    int warmup = 0;
    for (int a = 4; a < args.length; a++) {
      if (args[a].equals("--native")) ourModel = false;
      else if (args[a].equals("--warmup")) warmup = Integer.parseInt(args[++a]);
    }
    if (warmup > 0) runOnce(data, warmup, seed + 7919, ourModel, null);

    long start = System.nanoTime();
    double logz = runOnce(data, n, seed, ourModel, args[3]);
    double wall = (System.nanoTime() - start) / 1e9;
    System.out.println("logz " + logz);
    System.out.println("wall_s " + wall);
  }
}
