import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-! Triples indexed by their three places. Only the auxiliary seed will repeat a vertex. -/
namespace Triples
variable {V E : Type}

def Mono (f : E → Fin 3 → V) (c : V → Bool) (e : E) : Prop :=
  ∀ i j, c (f e i) = c (f e j)

def Critical (f : E → Fin 3 → V) : Prop :=
  (∀ c : V → Bool, ∃ e, Mono f c e) ∧
  ∀ e, ∃ c : V → Bool, ∀ e', Mono f c e' ↔ e' = e

def Occ (f : E → Fin 3 → V) (v : V) := {p : E × Fin 3 // f p.1 p.2 = v}

def Regular (f : E → Fin 3 → V) (d : ℕ) : Prop :=
  ∀ v, Nonempty (Occ f v ≃ Fin d)

def Simple (f : E → Fin 3 → V) : Prop := ∀ e, Function.Injective (f e)

end Triples
