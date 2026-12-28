import Sharp
import Upper
namespace Division

/-- A rational test for convergence of the precision-specific suprema.
The upper bound is strict for every admissible input. Every smaller
rational coefficient is exceeded at *each* sufficiently large precision. -/
def FullLimit : Prop := Upper ∧
  ∀ A B : Int, 0 < B → 2*A < 17*B →
    ∃ P, ∀ p : Nat, P ≤ p → ∃ x a y b, Beats A B p x a y b

end Division
