import Triples.Cycle

namespace Triples
open Loop

/-- Directed odd cycle with two occurrences at each tail. -/
def seed (t : ℕ) (e : Loop t) : Fin 3 → Loop t :=
  ![e, e, step e]

variable {t : ℕ}

theorem seed_mono (c : Loop t → Bool) (e : Loop t) :
    Mono (seed t) c e ↔ c e = c (step e) := by
  constructor
  · exact fun h => h 0 2
  · intro h i j
    fin_cases i <;> fin_cases j <;> simp [seed, h]

theorem seed_critical (t : ℕ) : Critical (seed t) := by
  constructor
  · intro c
    obtain ⟨x,h⟩ := obstruction c
    exact ⟨x,(seed_mono c x).mpr h⟩
  · exact fun e => ⟨mark e,fun x => (seed_mono _ _).trans (mark_pair _ _)⟩

def seedOcc (v : Loop t) : Fin 3 ≃ Occ (seed t) v where
  toFun i := ⟨(if i = 2 then back v else v, i),by
    fin_cases i <;> simp [seed]⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨e,i⟩,h⟩
    apply Subtype.ext
    fin_cases i <;> simp [seed] at h ⊢ <;> subst v <;> simp

theorem seed_regular (t : ℕ) : Regular (seed t) 3 :=
  fun v => ⟨(seedOcc v).symm⟩

end Triples
