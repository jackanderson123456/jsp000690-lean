/-
The last statement follows FormalConjectures/ErdosProblems/834.lean, part ii.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
This file supplies the proof and states the regular families.
-/
import Triples.Bridge
import Triples.Family

namespace Triples

theorem factor_succ (k : ℕ) : factor (k+1) = factor k * (9 * 2^k - 1) := by
  rw [factor]
  have h := Nat.two_pow_pos k
  congr 1
  omega

/-- A regular triple system whose weak chromatic number drops from three to
exactly two after any one edge deletion or any one vertex deletion. -/
def Realized (n d : ℕ) : Prop :=
  ∃ H : Finset (Finset (Fin n)),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
    (∀ e ∈ H, (H.erase e).HasHypergraphChromaticNumber 2) ∧
    (∀ v, (H.filter (fun e ↦ v ∉ e)).HasHypergraphChromaticNumber 2) ∧
    ∀ v, H.hypergraphDegree v = d

/-- For every k, every odd multiple of factor (k+1) is an admissible order. -/
theorem family_at (k t : ℕ) : Realized ((2*t+1) * factor (k+1)) (6 * 2^k) := by
  obtain ⟨V,E,iV,iE,f,hc,hr,hs,hv,_⟩ := systems t (k+1)
  rw [show 3 * 2^(k+1) = 6 * 2^k by rw [pow_succ]; ring] at hr
  have hd := Nat.mul_pos (show 0 < 6 by decide) (Nat.two_pow_pos k)
  obtain ⟨H,hu,hchi,he,hdv,hreg⟩ := bridge hc (hs (Nat.succ_pos _)) hr hd
  have hx := deletions_exact hu hchi he hdv
  rw [← hv]
  exact ⟨H,hu,hchi,hx.1,hx.2,hreg⟩

theorem infinite_orders (k N : ℕ) : ∃ n > N, Realized n (6 * 2^k) := by
  refine ⟨_,?_,family_at k N⟩
  have h := Nat.le_mul_of_pos_right (2*N+1) (factor_pos (k+1))
  omega

theorem unbounded (D N : ℕ) : ∃ d > D, ∃ n > N, Realized n d := by
  refine ⟨6 * 2^D,?_,infinite_orders D N⟩
  have h := Nat.lt_two_pow_self (n := D)
  omega

end Triples

namespace Erdos834

/-- The chromatic question from Erdős 834. No transversal assertion is made. -/
theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  obtain ⟨H,u,chi,he,hv,hd⟩ := Triples.family_at 1 0
  exact ⟨_,H,u,chi,fun e h => (he e h).1,fun v => (hv v).1,
    fun v => (hd v).symm ▸ (by decide : 7 ≤ 6 * 2^1)⟩

end Erdos834
