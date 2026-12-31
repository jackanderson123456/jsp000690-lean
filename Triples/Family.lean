import Triples.Degree
import Triples.Seed
import Triples.Witness
import Mathlib.Tactic.Ring

namespace Triples

/-- The order multiplier after k applications, starting from the auxiliary cycle. -/
def factor : ℕ → ℕ
  | 0 => 1
  | k+1 => factor k * (3 * (3 * 2^k - 1) + 2)

theorem factor_pos (k : ℕ) : 0 < factor k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (by omega)

theorem order_step {V E : Type} [Fintype V] [Fintype E] {m n : ℕ}
    (h : Fintype.card E = Fintype.card V * m) (hd : 3*m = n+1) :
    Fintype.card (Vert V E n) = Fintype.card V * (3*n+2) := by
  simp only [Vert, Flags, Loop, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h]
  rw [Nat.mul_assoc, Nat.mul_comm m, hd]
  ring

theorem count_step (E : Type) [Fintype E] (n : ℕ) :
    Fintype.card (Edge E n) = Fintype.card E * (3*n+2) * 2 := by
  simp only [Edge, Flags, Loop, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The seed repeats entries. From the first step onwards every triple is simple. -/
theorem systems (t k : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (f : E → Fin 3 → V),
      Critical f ∧ Regular f (3 * 2^k) ∧ (0 < k → Simple f) ∧
      Fintype.card V = (2*t+1) * factor k ∧ Fintype.card E = Fintype.card V * 2^k := by
  induction k with
  | zero =>
    refine ⟨Loop t, Loop t, inferInstance, inferInstance, seed t, seed_critical t, ?_,
      fun h => (Nat.lt_irrefl _ h).elim, ?_, ?_⟩
    · simpa using seed_regular t
    · simp [Loop,factor]
    · simp
  | succ k ih =>
    obtain ⟨V,E,iV,iE,f,hc,hr,_,hv,he⟩ := ih
    let n := 3 * 2^k - 1
    have hpow : 0 < 2^k := Nat.two_pow_pos k
    have hn : 0 < n := by unfold n; omega
    have heq : 3 * 2^k = n+1 := by unfold n; omega
    have hsize := order_step he heq
    refine ⟨Vert V E n, Edge E n, inferInstance, inferInstance, expand f n,
      expand_critical f n hc, ?_, fun _ => expand_simple f hn, ?_, ?_⟩
    · rw [heq] at hr
      rw [show 3 * 2^(k+1) = 2*(n+1) by rw [← heq, pow_succ]; ring]
      exact expand_regular f hr
    · rw [hsize,hv,factor,Nat.mul_assoc]
    · rw [count_step,hsize,he,pow_succ]
      ring

end Triples
