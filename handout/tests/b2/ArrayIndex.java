package b2;

import benchmark.internal.Benchmark;

public class ArrayIndex {
    public static int ArrayIndex(int[] a, int i) {
        if (a.length != 4) {
            return 0;
        }
        int x = a[i];
        a[i] = x + 4;
        if (i == 3 && a[i] == 6 && a[3 - i] == -3 && a[1] == 1 && a[2] == 2) {
            Benchmark.reach(1);
        }
        if (a[i] != x + 4) {
            Benchmark.reach(2);
        }
        if (i == 1 && a[i] == 2 * a[3 - i] + 1 && a[3 - i] == 5 && a[0] == -2 && a[3] == 4) {
            Benchmark.reach(3);
        }
        if (i < 0 || i >= a.length) {
            Benchmark.reach(4);
        }
        return a[3 - i];
    }
}
