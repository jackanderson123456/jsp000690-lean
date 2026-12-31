import Triples.Cycle

/-! Each occurrence acquires its own flag. A cycle at each old vertex
forces its flags to agree in every proper binary colouring. -/

namespace Triples
open Loop Sum
abbrev Flags (E : Type) := E × Fin 3
abbrev Vert (V E : Type) (n : ℕ) := Flags E ⊕ (V × Loop n)
abbrev Edge (E : Type) (n : ℕ) := E ⊕ (Flags E × Loop n)

variable {V E : Type} {n : ℕ} (f : E → Fin 3 → V)

def origin (p : Flags E) : V := f p.1 p.2

def expand (n : ℕ) : Edge E n → Fin 3 → Vert V E n
  | inl e => fun i => inl (e,i)
  | inr (p,x) => ![inl p, inr (origin f p, x), inr (origin f p, step x)]

theorem expand_simple (hn : 0 < n) : Simple (expand f n) := by
  rintro (e|⟨p,x⟩) i j h
  · exact congrArg Prod.snd (Sum.inl.inj h)
  · have hne := moves hn x
    have hne' := Ne.symm hne
    fin_cases i <;> fin_cases j <;> simp [expand, hne, hne'] at h ⊢

theorem outer_mono (c : Vert V E n → Bool) (e : E) :
    Mono (expand f n) c (inl e) ↔ ∀ i j : Fin 3, c (inl (e,i)) = c (inl (e,j)) :=
  Iff.rfl

theorem inner_mono (c : Vert V E n → Bool) (p : Flags E) (x : Loop n) :
    Mono (expand f n) c (inr (p,x)) ↔
    c (inl p) = c (inr (origin f p,x)) ∧
      c (inr (origin f p,x)) = c (inr (origin f p,step x)) := by
  constructor
  · exact fun h => ⟨h 0 1,h 1 2⟩
  · rintro ⟨h,k⟩ i j
    fin_cases i <;> fin_cases j <;> simp [expand,h,k]

/-- Read a binary colouring back from monochromatic pairs on the cycles. -/
theorem forced (hf : Critical f) (c : Vert V E n → Bool) :
    ∃ e, Mono (expand f n) c e := by
  by_contra! bad
  choose x hx using fun v : V => obstruction (fun i : Loop n => c (inr (v,i)))
  let a : V → Bool := fun v => !c (inr (v,x v))
  have copy (p : Flags E) : c (inl p) = a (origin f p) := by
    have h : c (inl p) ≠ c (inr (origin f p,x (origin f p))) := fun eq =>
      bad _ ((inner_mono f c p (x _)).mpr ⟨eq,hx _⟩)
    exact Bool.eq_not_of_ne h
  obtain ⟨e,h⟩ := hf.1 a
  apply bad (inl e)
  rw [outer_mono]
  exact fun i j => (copy (e,i)).trans ((h i j).trans (copy (e,j)).symm)

end Triples
