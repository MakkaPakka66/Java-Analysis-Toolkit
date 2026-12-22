package pku;

import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

/** Whole-project entry. Students own the analysis design inside this package. */
public class CourseAnalysis extends ProgramAnalysis<CourseResult> {
    public static final String ID = "pku-course";

    public CourseAnalysis(AnalysisConfig config) {
        super(config);
    }

    @Override
    public CourseResult analyze() {
        var result = solve();
        result.write();
        return result;
    }

    /** Picks the analysis based on which benchmark markers the program uses. */
    private CourseResult solve() {
        if (isA5()) {
            return new CombinedAnalysis().solve();
        }
        return hasPointerMarkers() ? new PointerAnalysis().solve() : new SignAnalysis().solve();
    }

    /**
     * A5 programs mix sign and pointer queries (some contain only pointer
     * queries).  The grading harness passes the task in {@code SA_PROFILE};
     * the package name and a mixed marker set are used as fallbacks for
     * local runs.
     */
    private boolean isA5() {
        String profile = System.getenv("SA_PROFILE");
        if (profile == null || profile.isEmpty()) {
            profile = System.getenv("SA_TASK");
        }
        if ("a5".equals(profile)) {
            return true;
        }
        JMethod main = World.get().getMainMethod();
        if (main != null && main.getDeclaringClass().getName().startsWith("a5.")) {
            return true;
        }
        boolean sign = false;
        boolean pointer = false;
        for (JClass c : World.get().getClassHierarchy().applicationClasses().toList()) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) continue;
                for (Stmt stmt : m.getIR()) {
                    if (!(stmt instanceof Invoke call)) continue;
                    if (!call.getMethodRef().getDeclaringClass().getName()
                            .equals("benchmark.internal.Benchmark")) continue;
                    String name = call.getMethodRef().getName();
                    if (name.equals("testSign")) sign = true;
                    if (name.equals("alloc") || name.equals("test")) pointer = true;
                    if (sign && pointer) return true;
                }
            }
        }
        return false;
    }

    /** Pointer queries may sit in callees, so scan every application method. */
    private boolean hasPointerMarkers() {
        for (JClass c : World.get().getClassHierarchy().applicationClasses().toList()) {
            for (JMethod m : c.getDeclaredMethods()) {
                if (m.isAbstract() || m.isNative()) continue;
                for (Stmt stmt : m.getIR()) {
                    if (!(stmt instanceof Invoke call)) continue;
                    if (!call.getMethodRef().getDeclaringClass().getName()
                            .equals("benchmark.internal.Benchmark")) continue;
                    String name = call.getMethodRef().getName();
                    if (name.equals("alloc") || name.equals("test")) return true;
                }
            }
        }
        return false;
    }
}
