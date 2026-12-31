import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRationalParity
import AlgebraicFPP.PlaneSimultaneous

/-! The quotient and section for the single orientation relation. -/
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

    (hn : (ParityTensor.diagonal (J := Gp E) (L := Gp B) (Y := Gp A) (pt v) (pt u)).Normal)
    (hsur : Function.Surjective v)
    (hgen : letI := a; Function.Surjective
      (TauCeti.Comodule.coordinateBialgHom (H := B) (Module.finBasis ℂ (ι → ℂ))))

include hi hs hy hv hu hp hd hn hsur hgen in
theorem compact_diagonal_lift (w : H →ₐc[ℂ] C) (hw : Function.Surjective w)
    (hc : AlgebraicPointsSeparate C) (hr : IsLinearlyReductive.{0} C)
    (hk : ∀ h : Gp H, (∃ z : C →ₐ[ℂ] ℂ, z.comp w.toAlgHom = h.ofConv) ↔ ψ h = 1) :
    ∃ V : CompactDiagonal H E ψ p, ∀ j, V.q j = 1 →
      array c ((pt v) j) = P.along (array d (p j)) ∧ ∃ l, (pt u) l = (pt v) j := by
  obtain ⟨R⟩ := P.diagonal_data (G := Gp E) (B := Gp A) (H := Gp H) (L := Gp B)
    (array c) (array d) (array a) (pt v) (pt u) p ψ D hi hs hy hv hu hp hd hn
  have hpos (z : Gp C) : ψ ((pt w) z) = 1 :=
    (hk _).mp ⟨z.ofConv,rfl⟩
  obtain ⟨b,hb⟩ := P.rational_diagonal c d a v u p ψ D hi hs hy hv hu hp hd
    w R hc hpos hsur hgen
  have ht (j : Gp E) (hj : p j = 1) (he : R.proj j = 1) : j = 1 := by
    obtain ⟨l,hl⟩ := (R.kernel j).mp he
    have h₀ : array a l = array a 1 := by
      have e := hp j
      rw [hj,← hl,hu,P.along_restrict] at e
      rw [← e,map_one,map_one]
    have h₁ := matrix_pair a a (Module.finBasis ℂ (ι → ℂ)) l 1 h₀
    have h₂ : l = 1 := by
      apply WithConv.ext
      ext x
      obtain ⟨y,rfl⟩ := hgen x
      exact AlgHom.congr_fun h₁ y
    have h₃ : (pt v) j = (pt v) 1 := by rw [← hl,h₂,map_one,map_one]
    apply WithConv.ext
    ext x
    obtain ⟨y,rfl⟩ := hsur x
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h₃) y
  refine ⟨{ I := R.I, q := R.proj, θ := R.sign, same := R.compatible, onto := R.onto, trivial := ht, C := C, w := w, surj := hw, points := hc, red := hr, b := b, ker := hk, sect := hb },?_⟩
  intro j hj
  obtain ⟨l,hl⟩ := (R.kernel j).mp hj
  exact ⟨by rw [hp,← hl,hu,P.along_restrict],l,hl⟩

#print axioms compact_diagonal_lift

end PairedFrame
end ClassicalFPP.OrdinaryGrading
