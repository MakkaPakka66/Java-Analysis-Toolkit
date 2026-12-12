package b2;

import benchmark.internal.Benchmark;

public class Allocation {
    public static int Allocation(int n) {
        if (n < 0) {
            Benchmark.reach(1);
        }
        int[] a = new int[n];
        if (a.length == 0) {
            Benchmark.reach(2);
        }
        if (a.length == 25) {
            a[1] = 4;
            if (a[0] == 0 && a[24] == 0 && a[1] == 4) {
                Benchmark.reach(3);
            }
            if (a[0] != 0 || a[24] != 0) {
                Benchmark.reach(4);
            }
        }
        return a.length;
    }
}
