package b2;

import benchmark.internal.Benchmark;

public class Alias {
    public static int Alias(int[] a) {
        int[] b = identity(a);
        if (a.length > 0 && a[a.length - 1] == 2) {
            a[a.length - 1] = 7;
            if (b[b.length - 1] == 7) {
                Benchmark.reach(1);
            }
            if (a[a.length - 1] != b[b.length - 1]) {
                Benchmark.reach(2);
            }
        }
        return b.length;
    }

    static int[] identity(int[] a) {
        return a;
    }
}
