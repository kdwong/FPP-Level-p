import ClassicalFPP.ProductNoncompactPointInclusions
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.ProductRationalLowestTypes

noncomputable section

open Representation WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

private theorem occurs_postcomp_injective {K U V W : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ K U}
    {σ : Representation ℂ K V} {π : Representation ℂ K W}
    (J : IntertwiningMap σ π) (hJ : Function.Injective J) : Occurs ρ σ → Occurs ρ π := by
  rintro ⟨f, hf⟩
  refine ⟨J.comp f, fun hz => hf ?_⟩
  apply IntertwiningMap.ext
  exact LinearMap.ext fun u => hJ ((DFunLike.congr_fun hz u).trans (map_zero J).symm)

private theorem occurs_transport {K U V Z W : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ K U} {σ : Representation ℂ K V}
    {π : Representation ℂ K Z} {υ : Representation ℂ K W}
    (E : ρ.Equiv σ) (F : π.Equiv υ) : Occurs ρ π → Occurs σ υ := by
  rintro ⟨f, hf⟩
  refine ⟨(F.toIntertwiningMap.comp f).comp E.symm.toIntertwiningMap, fun hz => hf ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  have h := DFunLike.congr_fun hz (E.toLinearEquiv u)
  change F.toLinearEquiv (f (E.toLinearEquiv.symm (E.toLinearEquiv u))) = 0 at h
  rw [E.toLinearEquiv.symm_apply_apply] at h
  exact F.toLinearEquiv.injective (h.trans F.toLinearEquiv.map_zero.symm)

private def tensor_equiv_right {K U V Z : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ K U}
    {σ : Representation ℂ K V} (E : ρ.Equiv σ) (π : Representation ℂ K Z) :
    (ρ.tprod π).Equiv (σ.tprod π) :=
  Representation.Equiv.mk (TensorProduct.congr E.toLinearEquiv (LinearEquiv.refl ℂ Z))
    (E.toIntertwiningMap.rTensor π).2

private theorem group_neighbor_left {G H U Z F P Q : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [FiniteDimensional ℂ Z]
    [Nontrivial Z] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (τ : Representation ℂ G U) (σ : Representation ℂ H Z) (κ : Representation ℂ G F)
    (p : Representation ℂ G P) (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.fst G H)) q) (hα : Function.Injective α)
    (hκ : Occurs κ (τ.tprod p)) :
    Occurs (Representation.tprod (κ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H)))
      ((Representation.tprod (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).tprod q) := by
  have hid : IntertwiningMap.id σ ≠ 0 := by
    intro hz
    obtain ⟨z, hz₀⟩ := exists_ne (0 : Z)
    exact hz₀ (DFunLike.congr_fun hz z)
  have ht := (occurs_externalTensor_iff κ σ (τ.tprod p) σ).mpr
    ⟨hκ, ⟨IntertwiningMap.id σ, hid⟩⟩
  exact occurs_postcomp_injective (externalTensorLeftTangentIntertwiner τ σ p q α)
    (externalTensorLeftTangentIntertwiner_injective τ σ p q α hα) ht

private theorem group_neighbor_right {G H U Z F P Q : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (τ : Representation ℂ G U) (σ : Representation ℂ H Z) (κ : Representation ℂ H F)
    (p : Representation ℂ H P) (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.snd G H)) q) (hα : Function.Injective α)
    (hκ : Occurs κ (σ.tprod p)) :
    Occurs (Representation.tprod (τ.comp (MonoidHom.fst G H)) (κ.comp (MonoidHom.snd G H)))
      ((Representation.tprod (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).tprod q) := by
  have hid : IntertwiningMap.id τ ≠ 0 := by
    intro hz
    obtain ⟨z, hz₀⟩ := exists_ne (0 : U)
    exact hz₀ (DFunLike.congr_fun hz z)
  have ht := (occurs_externalTensor_iff τ κ τ (σ.tprod p)).mpr
    ⟨⟨IntertwiningMap.id τ, hid⟩, hκ⟩
  exact occurs_postcomp_injective (externalTensorRightTangentIntertwiner τ σ p q α)
    (externalTensorRightTangentIntertwiner_injective τ σ p q α hα) ht

/-- The original rational neighbor condition is detected on separating compact points. -/
theorem isNeighbor_iff_point_occurs {A g K : Type*} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
    {P : CartanPair A g} [Group K] (D : CompactWeightData P)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv) (τ σ : CompactType A) :
    letI := P.adjoint
    D.IsNeighbor τ σ ↔ Occurs ((pointRepresentation σ.action).comp ε)
      (Representation.tprod ((pointRepresentation τ.action).comp ε)
        ((pointRepresentation (B := ℂ ⊗[ℝ] A) D.noncompact.instComodule).comp ε)) := by
  let _ := P.adjoint
  let _ := τ.action
  let _ := D.noncompact.instComodule
  have he := compactType_occurs_iff_point_occurs ε hε σ
    (tensor ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) D.noncompact)
  have ht := pointRepresentation_tensor (B := ℂ ⊗[ℝ] A) ε τ.action D.noncompact.instComodule
  simpa only [CompactWeightData.IsNeighbor, ht] using he

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h} {G H : Type*} [Group G] [Group H]
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
  (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

include ε₁ ε₂ h₁ h₂

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A neighboring compact type in the first factor remains a neighbor after
tensoring with any rational compact type of the second factor. -/
theorem isNeighbor_productRationalTensor_left
    (τ₁ σ₁ : CompactType A₁) (τ₂ : CompactType A₂)
    (τ σ : CompactType (A₁ ⊗[ℝ] A₂))
    (Fτ : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hFτ : Function.Bijective Fτ)
    (Fσ : letI := productRationalTensor σ₁.action τ₂.action; letI := σ.action
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin σ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin σ.dim → ℂ))
    (hFσ : Function.Bijective Fσ) (hn : D₁.IsNeighbor τ₁ σ₁) :
    (productCompactWeightData D₁ D₂ ha hb).IsNeighbor τ σ := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let _ := (productCartanPair P Q).adjoint
  let : Nontrivial (Fin τ₂.dim → ℂ) := τ₂.simple.1
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let p := (pointRepresentation (B := ℂ ⊗[ℝ] A₁) D₁.noncompact.instComodule).comp ε₁
  let q := (pointRepresentation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (productNoncompactSubcomodule D₁ D₂).instComodule).comp ε
  have hpoint := (isNeighbor_iff_point_occurs D₁ ε₁ h₁ τ₁ σ₁).mp hn
  have hx := group_neighbor_left (P := D₁.noncompact)
    (Q := productNoncompactSubcomodule D₁ D₂)
    ((pointRepresentation τ₁.action).comp ε₁) ((pointRepresentation τ₂.action).comp ε₂)
    ((pointRepresentation σ₁.action).comp ε₁) p q
    (productNoncompactLeftIntertwiner ε₁ ε₂ D₁ D₂)
    (productNoncompactLeftIntertwiner_injective ε₁ ε₂ D₁ D₂) hpoint
  have hcτ := productRationalTensor_pointRepresentation (U := Fin τ₁.dim → ℂ)
    (V := Fin τ₂.dim → ℂ) ε₁ ε₂ τ₁.action τ₂.action
  have hcσ := productRationalTensor_pointRepresentation (U := Fin σ₁.dim → ℂ)
    (V := Fin τ₂.dim → ℂ) ε₁ ε₂ σ₁.action τ₂.action
  rw [← hcσ, ← hcτ] at hx
  let Eτ := pointEquivOfBijectiveRationalHom (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ε
    (productRationalTensor τ₁.action τ₂.action) τ.action Fτ hFτ
  let Eσ := pointEquivOfBijectiveRationalHom (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ε
    (productRationalTensor σ₁.action τ₂.action) σ.action Fσ hFσ
  have hout := occurs_transport Eσ (tensor_equiv_right Eτ q) hx
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  exact (isNeighbor_iff_point_occurs (productCompactWeightData D₁ D₂ ha hb) ε hsep τ σ).mpr hout

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The corresponding neighboring-type inclusion for the second factor. -/
theorem isNeighbor_productRationalTensor_right
    (τ₁ : CompactType A₁) (τ₂ σ₂ : CompactType A₂)
    (τ σ : CompactType (A₁ ⊗[ℝ] A₂))
    (Fτ : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hFτ : Function.Bijective Fτ)
    (Fσ : letI := productRationalTensor τ₁.action σ₂.action; letI := σ.action
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin σ₂.dim → ℂ)) (Fin σ.dim → ℂ))
    (hFσ : Function.Bijective Fσ) (hn : D₂.IsNeighbor τ₂ σ₂) :
    (productCompactWeightData D₁ D₂ ha hb).IsNeighbor τ σ := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let _ := (productCartanPair P Q).adjoint
  let : Nontrivial (Fin τ₁.dim → ℂ) := τ₁.simple.1
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let p := (pointRepresentation (B := ℂ ⊗[ℝ] A₂) D₂.noncompact.instComodule).comp ε₂
  let q := (pointRepresentation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (productNoncompactSubcomodule D₁ D₂).instComodule).comp ε
  have hpoint := (isNeighbor_iff_point_occurs D₂ ε₂ h₂ τ₂ σ₂).mp hn
  have hx := group_neighbor_right (P := D₂.noncompact)
    (Q := productNoncompactSubcomodule D₁ D₂)
    ((pointRepresentation τ₁.action).comp ε₁) ((pointRepresentation τ₂.action).comp ε₂)
    ((pointRepresentation σ₂.action).comp ε₂) p q
    (productNoncompactRightIntertwiner ε₁ ε₂ D₁ D₂)
    (productNoncompactRightIntertwiner_injective ε₁ ε₂ D₁ D₂) hpoint
  have hcτ := productRationalTensor_pointRepresentation (U := Fin τ₁.dim → ℂ)
    (V := Fin τ₂.dim → ℂ) ε₁ ε₂ τ₁.action τ₂.action
  have hcσ := productRationalTensor_pointRepresentation (U := Fin τ₁.dim → ℂ)
    (V := Fin σ₂.dim → ℂ) ε₁ ε₂ τ₁.action σ₂.action
  rw [← hcσ, ← hcτ] at hx
  let Eτ := pointEquivOfBijectiveRationalHom (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ε
    (productRationalTensor τ₁.action τ₂.action) τ.action Fτ hFτ
  let Eσ := pointEquivOfBijectiveRationalHom (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ε
    (productRationalTensor τ₁.action σ₂.action) σ.action Fσ hFσ
  have hout := occurs_transport Eσ (tensor_equiv_right Eτ q) hx
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  exact (isNeighbor_iff_point_occurs (productCompactWeightData D₁ D₂ ha hb) ε hsep τ σ).mpr hout

end ClassicalFPP
