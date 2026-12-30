import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.Representations

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]
local notation "A" => ℂ ⊗[ℝ] A₀

/-- A compact type of multiplicity one belongs to exactly one term
of a finite internal direct sum. Equal summands are counted according
to their indices. No irreducible quotient of the sum is required. -/
theorem unique_compact_summand
    {I : Type*} [Fintype I] {S : I → Representations.{u} P}
    (b : Bicone S) (hb : b.IsBilimit) (δ : CompactType A₀)
    (hm : letI := δ.action
          letI := b.pt.coaction
          Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) b.pt.V) = 1) :
    ∃! i : I, δ.Occurs (S i).coaction := by
  classical
  letI := δ.action
  letI := b.pt.coaction
  let D := Hom ℂ A (Fin δ.dim → ℂ) b.pt.V
  letI : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  have hn : 0 < Module.finrank ℂ D := hm.symm ▸ Nat.zero_lt_one
  letI : Nontrivial D := Module.nontrivial_of_finrank_pos hn
  obtain ⟨a,ha⟩ := exists_ne (0 : D)
  obtain ⟨v,hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (Hom.ext (fun v ↦ h v))
  let ev : (b.pt ⟶ b.pt) →+ b.pt.V :=
    { toFun := fun z ↦ linearMap z (a v)
      map_zero' := by rw [linearMap_zero, LinearMap.zero_apply]
      map_add' := fun x y ↦ by rw [linearMap_add, LinearMap.add_apply] }
  obtain ⟨i,hi⟩ : ∃ i, linearMap (b.π i) (a v) ≠ 0 := by
    by_contra! h
    apply hv
    change ev (𝟙 b.pt) = 0
    rw [← IsBilimit.total hb, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change linearMap (b.ι i) (linearMap (b.π i) (a v)) = 0
    rw [h i, map_zero]
  letI := (S i).coaction
  refine ⟨i,⟨(toComoduleHom (morphism_intertwines (b.π i))).comp a,
    fun he ↦ hi (LinearMap.congr_fun he v)⟩, ?_⟩
  rintro j ⟨c,hc⟩
  by_contra hji
  letI := (S j).coaction
  let c₀ : D := (toComoduleHom (morphism_intertwines (b.ι j))).comp c
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hm c₀
  have hji₀ : b.ι j ≫ b.π i = 0 := by simp [Bicone.ι_π, hji]
  have hz₀ : z = 0 := by
    have h := congrArg (linearMap (b.π i)) (DFunLike.congr_fun hz v)
    change linearMap (b.π i) (z • a v) = linearMap (b.ι j ≫ b.π i) (c v) at h
    rw [map_smul, hji₀, linearMap_zero, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h).resolve_right hi
  have hc₀ : c₀ = 0 := by rw [← hz, hz₀, zero_smul]
  apply hc
  apply LinearMap.ext
  intro u
  have hjj : b.ι j ≫ b.π j = 𝟙 (S j) := by simp
  have h := congrArg (linearMap (b.π j)) (DFunLike.congr_fun hc₀ u)
  change linearMap (b.ι j ≫ b.π j) (c u) = linearMap (b.π j) 0 at h
  rw [hjj, linearMap_id, LinearMap.id_apply, map_zero] at h
  exact h

end ClassicalFPP.Representations
