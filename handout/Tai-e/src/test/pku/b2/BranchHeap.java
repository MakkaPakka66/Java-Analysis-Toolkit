package b2;

import benchmark.internal.Benchmark;

public class BranchHeap {
    public static int BranchHeap(int[] a, int n) {
        if (a.length != 2) {
            return 0;
        }
        int[] b = a;
        int x = a[0];
        if (n > 0) {
            b[0] = b[0] + 4;
        } else {
            b[0] = b[0] - 4;
        }
        if (n == 3 && x == 2 && a[1] == 1 && a[0] == x + 4) {
            Benchmark.reach(1);
        }
        if (n == -2 && x == 5 && a[1] == 1 && a[0] == x - 4) {
            Benchmark.reach(2);
        }
        if (n > 0 && a[0] == x - 4) {
            Benchmark.reach(3);
        }
        if (n <= 0 && a[0] == x + 4) {
            Benchmark.reach(4);
        }
        return a[0];
    }
}
