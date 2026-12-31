import Triples.Basic

/-! Odd cycles supply both the obstruction and all the single-edge witnesses. -/
namespace Triples

abbrev Loop (n : ℕ) := Fin (2*n+1)

namespace Loop

variable {n : ℕ}

def step (x : Loop n) : Loop n :=
  ⟨if x.val = 2*n then 0 else x.val+1, by split <;> omega⟩

def back (x : Loop n) : Loop n :=
  ⟨if x.val = 0 then 2*n else x.val-1, by split <;> omega⟩

@[simp] theorem step_back (x : Loop n) : step (back x) = x := by
  apply Fin.ext
  simp only [step, back]
  split_ifs <;> omega

@[simp] theorem back_step (x : Loop n) : back (step x) = x := by
  apply Fin.ext
  by_cases h : x.val = 2*n <;> simp [step, back, h]

theorem moves (hn : 0 < n) (x : Loop n) : step x ≠ x := by
  intro h
  have k := congrArg Fin.val h
  simp only [step] at k
  split at k <;> omega

/-- Alternate in the two directions from the endpoints of the selected pair. -/
def mark (i x : Loop n) : Bool :=
  decide (if x.val ≤ i.val then x.val%2 = i.val%2 else x.val%2 ≠ i.val%2)

@[simp] theorem mark_self (i : Loop n) : mark i i = true := by simp [mark]

theorem mark_pair (i x : Loop n) : mark i x = mark i (step x) ↔ x = i := by
  rw [Bool.eq_iff_iff]
  simp only [mark, decide_eq_true_eq, Fin.ext_iff]
  by_cases h : x.val = 2*n
  · have hs : (step x).val = 0 := by simp [step,h]
    rw [hs,h]
    split_ifs <;> constructor <;> intro k <;> omega
  · have hs : (step x).val = x.val+1 := by simp [step,h]
    rw [hs]
    split_ifs <;> constructor <;> intro k <;> omega

private theorem two {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem obstruction (c : Loop n → Bool) : ∃ x, c x = c (step x) := by
  by_contra! h
  have alt : ∀ (k : ℕ) (_hk : k ≤ 2*n), c ⟨k,by omega⟩ = c 0 ↔ k%2 = 0 := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hs : step (n:=n) ⟨k,by omega⟩ = ⟨k+1,by omega⟩ := by
        simp [step, show k ≠ 2*n by omega]
      have hd := h ⟨k,by omega⟩
      rw [hs] at hd
      by_cases he : k%2 = 0
      · rw [ih'.mpr he] at hd
        exact iff_of_false (Ne.symm hd) (by omega)
      · exact iff_of_true (two hd (mt ih'.mp he)) (by omega)
  have hlast := h ⟨2*n,by omega⟩
  have hs : step (n:=n) ⟨2*n,by omega⟩ = 0 := by simp [step]
  rw [hs] at hlast
  exact hlast ((alt (2*n) le_rfl).mpr (by omega))

end Loop
end Triples
