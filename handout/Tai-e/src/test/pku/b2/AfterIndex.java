package b2;

import benchmark.internal.Benchmark;

public class AfterIndex {
    public static int AfterIndex(int[] a, int i) {
        if (i < 0) {
            Benchmark.reach(1);
        }
        if (i == a.length) {
            Benchmark.reach(2);
        }
        if (a.length == 2 && a[0] == 1 && a[1] == 2 && i >= 0 && i < a.length) {
            Benchmark.reach(3);
        }
        write(a, i);
        if (a.length == 2 && a[1] == 2 && a[i] == 5) {
            Benchmark.reach(4);
        }
        return read(a, i + 1);
    }

    static void write(int[] a, int i) {
        a[i] = 5;
    }

    static int read(int[] a, int i) {
        return a[i];
    }
}
