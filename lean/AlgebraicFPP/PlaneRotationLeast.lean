import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationCharacter

/-! Passing to the least degrees in the factors away from a relative root. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneRotation


variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {T : ι → End ℂ V} {P : Submodule ℂ V} {ξ : ι → ℂ}
    {R : ι → End ℂ W} {𝒮 : Set (End ℂ W)}

/-- An operator moves the fixed rotations only by signs, and
the actions of the remaining factors can be passed through it. -/
structure Moves (R : ι → End ℂ W) (𝒮 : Set (End ℂ W)) (A : End ℂ W) : Prop where
  signs : ∃ a : ι → ℤˣ, ∀ i w, A (R i w) = ((a i).val:ℂ) • R i (A w)
  normal : ∀ Z ∈ 𝒮, ∃ B ∈ 𝒮, ∀ w, Z (A w) = A (B w)

theorem Moves.one : Moves R 𝒮 1 := by
  refine ⟨⟨fun _ ↦ 1,fun i w ↦ ?_⟩,fun z hz ↦ ⟨z,hz,fun _ ↦ rfl⟩⟩
  simp

theorem Moves.prod {A B : End ℂ W} (ha : Moves R 𝒮 A) (hb : Moves R 𝒮 B) :
    Moves R 𝒮 (A.comp B) := by
  constructor
  · obtain ⟨a,h⟩ := ha.signs
    obtain ⟨b,g⟩ := hb.signs
    refine ⟨fun i ↦ b i*a i,fun i w ↦ ?_⟩
    rw [LinearMap.comp_apply,g,map_smul,h,smul_smul,Units.val_mul,Int.cast_mul];rfl
  intro Z hz
  obtain ⟨Y,hy,h⟩ := ha.normal Z hz
  obtain ⟨X,hx,g⟩ := hb.normal Y hy
  exact ⟨X,hx,fun w ↦ (h (B w)).trans (congrArg A (g w))⟩

def Total (R : ι → End ℂ W) (𝒮 : Set (End ℂ W)) : Prop :=
  ∀ L : Submodule ℂ W, (∀ Z ∈ 𝒮, ∀ w ∈ L, Z w ∈ L) →
    (∀ A, Moves R 𝒮 A → ∀ w ∈ L, A w ∈ L) → L ≠ ⊥ → L = ⊤

theorem total_span (h : Total R 𝒮) (U : Submodule ℂ W) (hu : U ≠ ⊥)
    (hs : ∀ Z ∈ 𝒮, ∀ w ∈ U, Z w ∈ U) :
    Submodule.span ℂ {w | ∃ A, Moves R 𝒮 A ∧ ∃ v ∈ U, A v = w} = ⊤ := by
  let L := Submodule.span ℂ {w | ∃ A, Moves R 𝒮 A ∧ ∃ v ∈ U, A v = w}
  apply h
  · intro Z hz
    change L ≤ L.comap Z
    apply Submodule.span_le.mpr
    rintro _ ⟨A,ha,v,hv,rfl⟩
    obtain ⟨B,hb,he⟩ := ha.normal Z hz
    exact Submodule.subset_span ⟨A,ha,B v,hs _ hb v hv,(he v).symm⟩
  · intro A ha
    change L ≤ L.comap A
    apply Submodule.span_le.mpr
    rintro _ ⟨B,hb,v,hv,rfl⟩
    exact Submodule.subset_span ⟨A.comp B,ha.prod hb,v,hv,rfl⟩
  intro hz
  apply hu
  apply eq_bot_iff.mpr
  rw [←hz]
  exact fun v hv ↦ Submodule.subset_span ⟨1,Moves.one,v,hv,rfl⟩

theorem least_vector (ht : LocallyFinite T) (hc : ∀ i j, Function.Commute (T i) (T j))
    (hP : Stable T P)
    (h : Total R 𝒮) (f : Dual ℂ W) (hf : f ∈ joint R ξ) (hn : f ≠ 0)
    (q : V →ₗ[ℂ] W) (hq : ∀ i v, q (T i v) = R i (q v))
    (hs : ∀ Z ∈ 𝒮, ∀ w ∈ P.map q, Z w ∈ P.map q)
    (ne : P.map q ≠ ⊥) :
    ∃ (a : ι → ℤˣ) (v : V), v ∈ P ∧ v ≠ 0 ∧
      ∀ i, T i v = (((a i).val:ℂ) * ξ i) • v := by
  obtain ⟨A,ha,v,hv,he⟩ : ∃ A, Moves R 𝒮 A ∧ ∃ v ∈ P, f (A (q v)) ≠ 0 := by
    by_contra! e
    apply hn
    apply LinearMap.ext
    intro y
    have hy : y ∈ Submodule.span ℂ {w | ∃ A, Moves R 𝒮 A ∧ ∃ v ∈ P.map q, A v = w} := by
      rw [total_span h _ ne hs];exact Submodule.mem_top
    suffices hh : Submodule.span ℂ {w | ∃ A, Moves R 𝒮 A ∧ ∃ v ∈ P.map q, A v = w} ≤
        LinearMap.ker f from hh hy
    apply Submodule.span_le.mpr
    rintro _ ⟨A,ha,_,⟨v,hv,rfl⟩,rfl⟩
    exact e A ha v hv
  obtain ⟨a,he'⟩ := ha.signs
  refine ⟨a,right_weight ht hc hP (f.comp (A.comp q)) ?_ hv he⟩
  intro i w _
  simp only [LinearMap.comp_apply,hq,he',map_smul,smul_eq_mul,hf i,mul_assoc]

#print axioms least_vector
end ClassicalFPP.SectionSeven.PlaneRotation
