package b2;

import benchmark.internal.Benchmark;

public class RebindAfterAlias {
    public static int RebindAfterAlias(int[] a) {
        if (a.length != 1 || a[0] != 2) {
            return 0;
        }
        int[] b = a;
        int[] c = replace(b);
        if (a[0] == 4 && b[0] == 4 && c[0] == -2) {
            Benchmark.reach(1);
        }
        c[0] = 6;
        if (a[0] == 6 || b[0] != 4) {
            Benchmark.reach(2);
        }
        b = c;
        b[0] = 7;
        if (c[0] == 7 && a[0] == 4) {
            Benchmark.reach(3);
        }
        return a[0];
    }

    static int[] replace(int[] a) {
        a[0] = 4;
        a = new int[1];
        a[0] = -2;
        return a;
    }
}
