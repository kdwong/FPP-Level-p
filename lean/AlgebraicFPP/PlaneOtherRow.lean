import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndObstruction
import AlgebraicFPP.PlaneOtherMaps

/-! Lowest norms for the product of a short end with the unchanged planes. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}



open PlaneRotation
variable {ι Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {T : ι → End ℂ W} {𝒜 : Set (End ℂ W)}
    {R : ι → End ℂ Y} {𝒮 : Set (End ℂ Y)}
    {S : Submodule ℂ W} {ξ : ι → ℂ} {k b : ℕ}

def rowsIn (S : Submodule ℂ W) (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (D : Finset I) (E : End ℂ W) (K : I → I → End ℂ W) (θ q : ℂ) :
    Submodule ℂ (X →ₗ[ℂ] W) where
  carrier := {p | Row F D E K θ q p ∧ ∀ s, p s ∈ S}
  zero_mem' := ⟨⟨by simp,by simp⟩,fun _ ↦ S.zero_mem⟩
  add_mem' := by
    intro p f hp hf
    refine ⟨⟨?_,?_⟩,fun s ↦ S.add_mem (hp.2 s) (hf.2 s)⟩
    · intro s
      simp only [LinearMap.add_apply,map_add,hp.1.even,hf.1.even,smul_add]
    intro i hi j hj he s
    simp only [LinearMap.add_apply,map_add,hp.1.odd _ hi _ hj he,hf.1.odd _ hi _ hj he]
  smul_mem' := by
    intro c p hp
    refine ⟨⟨?_,?_⟩,fun s ↦ S.smul_mem c (hp.2 s)⟩
    · intro s
      simp only [LinearMap.smul_apply,map_smul,hp.1.even]
      rw [smul_comm]
    intro i hi j hj he s
    simp only [LinearMap.smul_apply,map_smul,hp.1.odd _ hi _ hj he]

def PreservesRow (S : Submodule ℂ W) (D : Finset I) (E : End ℂ W)
    (K : I → I → End ℂ W) (Z : End ℂ W) : Prop :=
  (∀ w ∈ S, Z w ∈ S) ∧ Function.Commute E Z ∧
    ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Function.Commute (K i j) Z

theorem post_mem [FiniteDimensional ℂ X] {Z : End ℂ W} (hz : PreservesRow S D E K Z)
    (hp : p ∈ rowsIn S F D E K θ q) : post X Z p ∈ rowsIn S F D E K θ q := by
  refine ⟨⟨?_,?_⟩,fun s ↦ hz.1 _ (hp.2 s)⟩
  · intro s
    rw [post_apply,hz.2.1 _,hp.1.even,map_smul]
  intro i hi j hj he s
  rw [post_apply,post_apply,hz.2.2 _ hi _ hj he _,hp.1.odd _ hi _ hj he]

theorem least_row [FiniteDimensional ℂ X] (h : Factors T 𝒜 R 𝒮 ξ)
    (ht : ∀ i, PreservesRow S D E K (T i)) (ha : ∀ A ∈ 𝒜, PreservesRow S D E K A)
    (hp : Row F D E K θ q p) (hs : ∀ s, p s ∈ S) (hn : p ≠ 0) :
    ∃ (a : ι → ℤˣ) (f : X →ₗ[ℂ] W), Row F D E K θ q f ∧ (∀ s, f s ∈ S) ∧ f ≠ 0 ∧
      ∀ i s, T i (f s) = (((a i).val:ℂ) * ξ i) • f s := by
  let P := rowsIn S F D E K θ q
  have hu : PlaneRotation.Stable (fun i ↦ post X (T i)) P :=
    fun i _ hy ↦ post_mem (ht i) hy
  have hv : ∀ A ∈ post X '' 𝒜, ∀ y ∈ P, A y ∈ P := by
    rintro _ ⟨A,hA,rfl⟩ _ hy
    exact post_mem (ha A hA) hy
  obtain ⟨a,f,hf,hf',he⟩ := (h.postcompose X).occurs hu hv (v := p) ⟨hp,hs⟩ hn
  exact ⟨a,f,hf.1,hf.2,hf',fun i s ↦ LinearMap.congr_fun (he i) s⟩

#print axioms least_row
end ClassicalFPP.SectionSeven.PlaneEnd
