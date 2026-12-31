import Triples.Expand

namespace Triples
open Loop Sum
variable {V E : Type} {n : ℕ} (f : E → Fin 3 → V)

/-- The flag occurs once in the outer edge and once at each cycle pair. -/
def flagSlot (n : ℕ) (p : Flags E) : Unit ⊕ Loop n → Occ (expand f n) (inl p)
  | inl _ => ⟨(inl p.1,p.2),rfl⟩
  | inr i => ⟨(inr (p,i),0),rfl⟩

theorem flag_bijective (p : Flags E) : Function.Bijective (flagSlot f n p) := by
  constructor
  · rintro (⟨⟩|i) (⟨⟩|j) h <;> have k := congrArg Subtype.val h <;>
      simp [flagSlot] at k ⊢
    assumption
  · rintro ⟨⟨e,j⟩,h⟩
    cases e with
    | inl a =>
      change inl (β:=V × Loop n) (a,j) = inl p at h
      obtain rfl := Sum.inl.inj h
      exact ⟨inl (),rfl⟩
    | inr q =>
      rcases q with ⟨q,i⟩
      fin_cases j <;> simp [expand] at h
      subst p
      exact ⟨inr i,rfl⟩

/-- The cycle vertex occurs at both adjacent pairs for each old incidence. -/
def ringSlot (v : V) (x : Loop n) :
    Occ f v × Bool → Occ (expand f n) (inr (v,x))
  | (p,false) => ⟨(inr (p.val,x),1),by
      change inr (α:=Flags E) (origin f p.val,x) = inr (v,x)
      rw [show origin f p.val = v from p.property]⟩
  | (p,true) => ⟨(inr (p.val,back x),2),by
      change inr (α:=Flags E) (origin f p.val,step (back x)) = inr (v,x)
      rw [show origin f p.val = v from p.property,step_back]⟩

theorem ring_bijective (v : V) (x : Loop n) : Function.Bijective (ringSlot f v x) := by
  constructor
  · rintro ⟨p,b⟩ ⟨q,c⟩ h
    have k := congrArg Subtype.val h
    cases b <;> cases c <;> simp [ringSlot] at k ⊢ <;> exact Subtype.ext k
  · rintro ⟨⟨e,j⟩,h⟩
    cases e with
    | inl a => simp [expand] at h
    | inr q =>
      rcases q with ⟨q,i⟩
      fin_cases j <;> simp [expand] at h
      · rcases h with ⟨h₀,rfl⟩
        exact ⟨(⟨q,h₀⟩,false),rfl⟩
      · rcases h with ⟨h₀,rfl⟩
        exact ⟨(⟨q,h₀⟩,true),Subtype.ext (by simp [ringSlot])⟩

theorem expand_regular (h : Regular f (n+1)) :
    Regular (expand f n) (2*(n+1)) := by
  rintro (p|⟨v,x⟩)
  · refine ⟨(Equiv.ofBijective _ (flag_bijective f p)).symm.trans
      (Fintype.equivFinOfCardEq ?_)⟩
    simp [Loop]
    omega
  · obtain ⟨e⟩ := h v
    refine ⟨(Equiv.ofBijective _ (ring_bijective f v x)).symm.trans
      ((Equiv.prodCongr e (Equiv.refl Bool)).trans (Fintype.equivFinOfCardEq ?_))⟩
    simp [Nat.mul_comm]

end Triples
