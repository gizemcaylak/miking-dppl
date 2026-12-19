// Stand-in for Lucene 3.x BitUtil, which the authors' jar omits: OpenBitSet calls it,
// and PosetSMC reaches OpenBitSet when merging two leaves with no ambiguous sites.
// Each pop_* counts the set bits of a word-wise combination of words
// [wordOffset, wordOffset + numWords).
package org.apache.lucene.util;

public final class BitUtil {
  public static long pop_array(long[] a, int wordOffset, int numWords) {
    long n = 0;
    for (int i = wordOffset; i < wordOffset + numWords; i++) n += Long.bitCount(a[i]);
    return n;
  }
  public static long pop_intersect(long[] a, long[] b, int wordOffset, int numWords) {
    long n = 0;
    for (int i = wordOffset; i < wordOffset + numWords; i++) n += Long.bitCount(a[i] & b[i]);
    return n;
  }
  public static long pop_union(long[] a, long[] b, int wordOffset, int numWords) {
    long n = 0;
    for (int i = wordOffset; i < wordOffset + numWords; i++) n += Long.bitCount(a[i] | b[i]);
    return n;
  }
  public static long pop_andnot(long[] a, long[] b, int wordOffset, int numWords) {
    long n = 0;
    for (int i = wordOffset; i < wordOffset + numWords; i++) n += Long.bitCount(a[i] & ~b[i]);
    return n;
  }
  public static long pop_xor(long[] a, long[] b, int wordOffset, int numWords) {
    long n = 0;
    for (int i = wordOffset; i < wordOffset + numWords; i++) n += Long.bitCount(a[i] ^ b[i]);
    return n;
  }
  public static int ntz(long x) {
    return Long.numberOfTrailingZeros(x);
  }
}
