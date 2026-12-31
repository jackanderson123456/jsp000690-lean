/-
The five Finset definitions are adapted from Formal Conjectures,
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean
at 384a0d0e79b08027ae992a3feda8fa75c794806a.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (see LICENSE-APACHE).
-/
import Triples.Basic
import Mathlib.Data.Finset.Erase

namespace Finset
variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun e ↦ v ∈ e)).card

end Finset

namespace Triples

open Finset
variable {V W E : Type} [DecidableEq W] {f : E → Fin 3 → V} {d : ℕ}

private def edge (f : E → Fin 3 → V) (g : V ≃ W) (e : E) : Finset W :=
  univ.image (fun i ↦ g (f e i))

private theorem at_edge {g : V ≃ W} {e : E} {w : W} :
    w ∈ edge f g e ↔ ∃ i, g (f e i) = w := by
  simp [edge]

private theorem constant_iff {g : V ≃ W} {e : E} {c : V → Bool} :
    Mono f c e ↔ ∀ x ∈ edge f g e, ∀ y ∈ edge f g e, c (g.symm x) = c (g.symm y) := by
  constructor
  · intro h x hx y hy
    obtain ⟨i, rfl⟩ := at_edge.mp hx
    obtain ⟨j, rfl⟩ := at_edge.mp hy
    simpa using h i j
  · intro h i j
    simpa using h _ (at_edge.mpr ⟨i, rfl⟩) _ (at_edge.mpr ⟨j, rfl⟩)

/-- Each index has a colouring separating it from all other indices. -/
private theorem distinct_edges (g : V ≃ W) (hc : Critical f) : Function.Injective (edge f g) := by
  intro a b h
  obtain ⟨c, he⟩ := hc.2 b
  apply (he a).mp
  rw [constant_iff (g := g), h, ← constant_iff]
  exact (he b).mpr rfl

variable [Fintype E]

private def family (f : E → Fin 3 → V) (g : V ≃ W) : Finset (Finset W) :=
  univ.image (edge f g)

private theorem in_family {g : V ≃ W} {s : Finset W} :
    s ∈ family f g ↔ ∃ e, edge f g e = s := by
  simp [family]

private theorem uniform (g : V ≃ W) (hs : Simple f) : (family f g).IsUniform 3 := by
  intro s h
  obtain ⟨e, rfl⟩ := in_family.mp h
  unfold edge
  change (univ.image (g ∘ f e)).card = 3
  rw [card_image_of_injective _ (g.injective.comp (hs e)), card_univ, Fintype.card_fin]

/-- Relabelled edges through w correspond bijectively to occurrences of its preimage. -/
private theorem degree (g : V ≃ W) (hc : Critical f) (hs : Simple f) (hr : Regular f d)
    (w : W) : (family f g).hypergraphDegree w = d := by
  let S := (family f g).filter (fun e ↦ w ∈ e)
  let a : Occ f (g.symm w) → S := fun p ↦
    ⟨edge f g p.val.1, mem_filter.mpr
      ⟨in_family.mpr ⟨_, rfl⟩, at_edge.mpr ⟨p.val.2, g.eq_symm_apply.mp p.property⟩⟩⟩
  have h : Function.Bijective a := by
    constructor
    · rintro ⟨⟨e, i⟩, hi⟩ ⟨⟨e', j⟩, hj⟩ he
      have : e = e' := distinct_edges g hc (congrArg Subtype.val he)
      subst e'
      have h' : i = j := hs e (hi.trans hj.symm)
      subst j
      rfl
    · rintro ⟨s, hs'⟩
      obtain ⟨hs₁, hs₂⟩ := mem_filter.mp hs'
      obtain ⟨e, rfl⟩ := in_family.mp hs₁
      obtain ⟨i, hi⟩ := at_edge.mp hs₂
      exact ⟨⟨(e, i), g.eq_symm_apply.mpr hi⟩, rfl⟩
  obtain ⟨b⟩ := hr (g.symm w)
  exact card_eq_of_equiv_fin ((Equiv.ofBijective a h).symm.trans b)

private theorem no_small (g : V ≃ W) (hc : Critical f) :
    ∀ k < 3, ¬ (family f g).HypergraphColorable k := by
  rintro k hk ⟨c, proper⟩
  let t : Fin k → Bool := fun i ↦ decide (i.val = 0)
  have ht : Function.Injective t := by
    intro i j h
    simp only [t, decide_eq_decide] at h
    apply Fin.ext
    omega
  obtain ⟨e, he⟩ := hc.1 (fun v ↦ t (c (g v)))
  obtain ⟨x, hx, y, hy, hxy⟩ := proper _ (in_family.mpr ⟨e, rfl⟩)
  obtain ⟨i, rfl⟩ := at_edge.mp hx
  obtain ⟨j, rfl⟩ := at_edge.mp hy
  exact hxy (ht (he i j))

private theorem drop (g : V ≃ W) (hc : Critical f) (e : E) {U : Finset (Finset W)}
    (hu : U ⊆ family f g) (he : edge f g e ∉ U) : U.HypergraphColorable 2 := by
  obtain ⟨c, hc'⟩ := hc.2 e
  let t : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  have ht : Function.Injective t := by decide
  refine ⟨fun w ↦ t (c (g.symm w)), ?_⟩
  intro s h
  obtain ⟨a, rfl⟩ := in_family.mp (hu h)
  by_contra! bad
  apply he
  have ha : a = e := (hc' a).mp ((constant_iff (g := g)).mpr
    (fun x hx y hy ↦ ht (bad x hx y hy)))
  rwa [← ha]

private theorem recolor {H : Finset (Finset W)} (u : H.IsUniform 3) {w : W}
    (hc : (H.filter (fun e ↦ w ∉ e)).HypergraphColorable 2) : H.HypergraphColorable 3 := by
  obtain ⟨c, hp⟩ := hc
  refine ⟨fun v ↦ if v = w then 2 else (c v).castSucc, ?_⟩
  intro s hs
  by_cases h : w ∈ s
  · obtain ⟨y, hy, hne⟩ := s.exists_mem_ne (by rw [u s hs]; decide) w
    refine ⟨w, h, y, hy, ?_⟩
    simp only [hne, ↓reduceIte]
    intro h'
    have hval := congrArg Fin.val h'
    change 2 = (c y).val at hval
    omega
  · obtain ⟨x, hx, y, hy, hxy⟩ := hp s (mem_filter.mpr ⟨hs, h⟩)
    refine ⟨x, hx, y, hy, ?_⟩
    have h₁ : x ≠ w := fun he ↦ h (he ▸ hx)
    have h₂ : y ≠ w := fun he ↦ h (he ▸ hy)
    simp only [h₁, h₂, ↓reduceIte]
    intro h'
    have hv := congrArg Fin.val h'
    exact hxy (Fin.ext hv)

/-- Convert the occurrence construction to the finite hypergraphs of Erdős 834 (ii). -/
theorem bridge [Fintype V] (hc : Critical f) (hs : Simple f) (hr : Regular f d) (hd : 0 < d) :
    ∃ H : Finset (Finset (Fin (Fintype.card V))),
      H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v, H.hypergraphDegree v = d := by
  let g := Fintype.equivFin V
  have dv := degree g hc hs hr
  have del : ∀ v, ((family f g).filter (fun e ↦ v ∉ e)).HypergraphColorable 2 := by
    intro v
    have h := dv v
    unfold hypergraphDegree at h
    obtain ⟨s, hs'⟩ := card_pos.mp (hd.trans_eq h.symm)
    obtain ⟨hm, hv⟩ := mem_filter.mp hs'
    obtain ⟨e, rfl⟩ := in_family.mp hm
    apply drop g hc e (filter_subset _ _)
    simp [hv]
  obtain ⟨e, _⟩ := hc.1 (fun _ ↦ false)
  refine ⟨family f g, uniform g hs, ⟨recolor (uniform g hs) (del (g (f e 0))),
    no_small g hc⟩, ?_, del, dv⟩
  intro s h
  obtain ⟨a, rfl⟩ := in_family.mp h
  exact drop g hc a (erase_subset _ _) (notMem_erase _ _)

omit [DecidableEq W] in
private theorem exact_two {H : Finset (Finset W)} (hn : H.Nonempty)
    (hc : H.HypergraphColorable 2) : H.HasHypergraphChromaticNumber 2 := by
  refine ⟨hc, ?_⟩
  rintro k hk ⟨c, hp⟩
  obtain ⟨s, hs⟩ := hn
  obtain ⟨x, _, y, _, hne⟩ := hp s hs
  apply hne
  apply Fin.ext
  omega

/-- If all edges contained w, putting w alone in one colour class would suffice. -/
private theorem avoiding {H : Finset (Finset W)} (u : H.IsUniform 3)
    (chi : H.HasHypergraphChromaticNumber 3) (w : W) : ∃ e ∈ H, w ∉ e := by
  by_contra! hall
  apply chi.2 2 (by decide)
  refine ⟨fun v ↦ if v = w then 0 else 1, ?_⟩
  intro e he
  obtain ⟨v, hv, hne⟩ := e.exists_mem_ne (by rw [u e he]; decide) w
  refine ⟨w, hall e he, v, hv, ?_⟩
  simp [hne]

/-- Both kinds of deletion leave an edge, so the chromatic number drops to exactly two. -/
theorem deletions_exact {H : Finset (Finset W)} (u : H.IsUniform 3)
    (chi : H.HasHypergraphChromaticNumber 3)
    (delE : ∀ e ∈ H, (H.erase e).HypergraphColorable 2)
    (delV : ∀ v, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) :
    (∀ e ∈ H, (H.erase e).HasHypergraphChromaticNumber 2) ∧
    (∀ v, (H.filter (fun e ↦ v ∉ e)).HasHypergraphChromaticNumber 2) := by
  constructor
  · intro e he
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rw [u e he]; decide)
    obtain ⟨s, hs, hn⟩ := avoiding u chi v
    have hne : s ≠ e := fun h ↦ hn (h.symm ▸ hv)
    exact exact_two ⟨s, mem_erase.mpr ⟨hne, hs⟩⟩ (delE e he)
  · intro v
    obtain ⟨s, hs, hn⟩ := avoiding u chi v
    exact exact_two ⟨s, mem_filter.mpr ⟨hs, hn⟩⟩ (delV v)

end Triples
