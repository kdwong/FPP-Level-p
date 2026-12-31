import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalData
import AlgebraicFPP.PlaneMatrixFactor

/-! The rational map from the determinant kernel into the compact centralizer. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 240000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)

open SectionSeven SectionSeven.ParityTensor
open PlaneRotation RationalComodule
variable {A B C E H : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing E] [HopfAlgebra ℂ E]
    [CommRing C] [HopfAlgebra ℂ C] [CommRing H] [HopfAlgebra ℂ H]
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

variable (c : TauCeti.Comodule ℂ A (J → ℂ))
    (d : TauCeti.Comodule ℂ H (ι → ℂ)) (a : TauCeti.Comodule ℂ B (ι → ℂ))
    (v : A →ₐc[ℂ] E) (u : A →ₐc[ℂ] B)
    (p : WithConv (E →ₐ[ℂ] ℂ) →* WithConv (H →ₐ[ℂ] ℂ)) (ψ : WithConv (H →ₐ[ℂ] ℂ) →* ℤˣ) (D : Matrix ι ι ℂ)
    (hi : Function.Injective (array d))
    (hs : ∀ N, (∃ h, array d h = N) ↔ Nᵀ*N=1 ∧ ⁅D,N⁆=0)
    (hy : ∀ N, (∃ t, array a t = N) ↔ Nᵀ*N=1 ∧ N.det=1)
    (hv : ∀ k, (∃ g, (pointPullback v) g = k) ↔ ⁅P.frame.gl D,array c k⁆=0)
    (hu : ∀ t, array c ((pointPullback u) t) = P.along (array a t))
    (hp : ∀ g, array d (p g) = P.frame.restrict (array c ((pointPullback v) g)))
    (hd : ∀ h, (array d h).det = signValue (ψ h))

include hi hs hy hv hu hp hd in
theorem rational_diagonal (w : H →ₐc[ℂ] C)
    (R : DiagonalQuotient (J := Gp E) (Y := Gp A) (H := Gp H) (L := Gp B) (pt v) (pt u) p ψ)
    (hc : AlgebraicPointsSeparate C)
    (hpos : ∀ z, ψ ((pt w) z) = 1)
    (hsur : Function.Surjective v)
    (hgen : letI := a; Function.Surjective
      (TauCeti.Comodule.coordinateBialgHom (H := B) (Module.finBasis ℂ (ι → ℂ)))) :
    ∃ b : E →ₐc[ℂ] C, ∀ z, p ((pt b) z) = (pt w) z ∧ R.proj ((pt b) z) = 1 := by
  have hit (z : Gp C) : ∃ t : Gp B, array a t = array d ((pt w) z) :=
    (hy _).mpr ⟨((hs _).mp ⟨_,rfl⟩).1,by rw [hd,hpos,signValue_one]⟩
  obtain ⟨r,hr⟩ := matrix_factor a d (Module.finBasis ℂ (ι → ℂ)) hgen hc w hit
  have h (z : Gp C) : ∃ g : Gp E, p g = (pt w) z ∧ (pt v) g = (pt (r.comp u)) z ∧
      R.proj g = 1 := by
    obtain ⟨t,he⟩ := hit z
    obtain ⟨g,hg,e⟩ := P.lift_match (G := Gp E) (B := Gp A) (H := Gp H) (L := Gp B) (array c) (array d) (array a) (pt v) (pt u) p D
      hi hs hv hu hp _ _ he
    refine ⟨g,hg,?_,(R.kernel _).mpr ⟨t,e⟩⟩
    change (pt v) g = (pt u) ((pt r) z)
    rw [hr _ t he,e]
  obtain ⟨b,hb⟩ := point_factor v (r.comp u) hsur hc (fun z ↦ by
    obtain ⟨g,_,e,_⟩ := h z
    exact ⟨g,e⟩)
  refine ⟨b,fun z ↦ ?_⟩
  obtain ⟨g,hg,e,he⟩ := h z
  rw [hb _ _ e]
  exact ⟨hg,he⟩

#print axioms rational_diagonal
end PairedFrame
end ClassicalFPP.OrdinaryGrading
