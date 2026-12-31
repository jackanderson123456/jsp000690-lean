import Triples.Expand

namespace Triples
open Loop Sum

variable {V E : Type} {n : ℕ} (f : E → Fin 3 → V)

def lift (n : ℕ) (a : V → Bool) : Vert V E n → Bool
  | inl p => a (origin f p)
  | inr (v,_) => !a v

theorem lift_private (a : V → Bool) (e : E) (ha : ∀ b, Mono f a b ↔ b = e) :
    ∀ b, Mono (expand f n) (lift f n a) b ↔ b = inl e := by
  rintro (b|⟨p,x⟩)
  · rw [Sum.inl.injEq]
    exact ha b
  · simp [inner_mono, lift]

/-- Mark the endpoints of the designated pair with the flipped colour. -/
def shade (b : Bool) (i x : Loop n) : Bool :=
  if mark i x then !b else b

@[simp] theorem shade_self (b : Bool) (i : Loop n) : shade b i i = (!b) := by
  simp [shade]

theorem shade_pair (b : Bool) (i x : Loop n) :
    shade b i x = shade b i (step x) ↔ x = i := by
  rw [← mark_pair]
  unfold shade
  cases b <;> cases mark i x <;> cases mark i (step x) <;> decide

section
variable [DecidableEq V] [DecidableEq E]

def flipAt (a : V → Bool) (p : Flags E) (i : Loop n) : Vert V E n → Bool
  | inl q => if q = p then !a (origin f q) else a (origin f q)
  | inr (v,x) => if v = origin f p then shade (a v) i x else !a v

theorem no_outer (a : V → Bool) (p : Flags E) (i : Loop n)
    (ha : ∀ b, Mono f a b ↔ b = p.1) (b : E) :
    ¬ Mono (expand f n) (flipAt f a p i) (inl b) := by
  rw [outer_mono]
  intro h
  rcases p with ⟨e,j⟩
  change ∀ b, Mono f a b ↔ b = e at ha
  by_cases he : b = e
  · subst b
    obtain ⟨k,hk⟩ := exists_ne j
    have eq := (ha e).mpr rfl j k
    have contra := h j k
    simp [flipAt,origin,hk,eq] at contra
  · apply he
    apply (ha b).mp
    intro k l
    simpa [flipAt,origin,he] using h k l

theorem flip_inner (a : V → Bool) (p : Flags E) (i : Loop n) (q : Flags E) (x : Loop n) :
    Mono (expand f n) (flipAt f a p i) (inr (q,x)) ↔ q = p ∧ x = i := by
  rw [inner_mono]
  by_cases hp : q = p
  · subst q
    simp only [flipAt, ite_true, shade_pair, true_and]
    exact ⟨And.right,fun h => ⟨by rw [h,shade_self],h⟩⟩
  by_cases hv : origin f q = origin f p
  · simp only [flipAt, hp, hv, ↓reduceIte, shade_pair]
    constructor
    · rintro ⟨contra,rfl⟩
      simp [shade_self] at contra
    · exact fun h => h.1.elim
  · simp [flipAt,hp,hv]

end

theorem expand_critical (n : ℕ) (hf : Critical f) : Critical (expand f n) := by
  classical
  refine ⟨forced f hf,?_⟩
  rintro (e|⟨p,i⟩)
  · obtain ⟨a,h⟩ := hf.2 e
    exact ⟨lift f n a,lift_private f a e h⟩
  · obtain ⟨a,h⟩ := hf.2 p.1
    refine ⟨flipAt f a p i,?_⟩
    rintro (e|⟨q,x⟩)
    · simp [no_outer f a p i h e]
    · simpa only [Sum.inr.injEq,Prod.mk.injEq] using flip_inner f a p i q x

end Triples
