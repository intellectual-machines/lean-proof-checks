import Influence.Fourier
import Influence.Hyper
import Influence.Low
import Influence.Restrict
import Influence.Symm
import Influence.Count
import Influence.Captured
import Influence.Final

/-!
Theorem 1.1 of "A uniform influence bound for hypergraph properties" (openai/math family 186),
assembled from the eight pieces.
-/
namespace Influence

theorem main_theorem : MainTheorem :=
  Final.main Fourier.var_eq Fourier.weighted
    (Captured.captured
      (Restrict.restrict_bound
        (Low.low Fourier.parseval Fourier.var_eq Fourier.weighted (Hyper.hyper Fourier.parseval))
        Fourier.parseval)
      Symm.symm Count.count Count.capture)

end Influence

#print axioms Influence.main_theorem
