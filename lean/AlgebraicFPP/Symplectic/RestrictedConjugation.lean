import SharedGK.RationalRepresentations.Points
import ClassicalFPP.PairCoordinateTransport

/-! Matrix form of a conjugation action on an invariant subspace after restriction. -/

noncomputable section
open Matrix WithConv ClassicalFPP.RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

theorem restricted_conjugation_matrix
    {C B X Y I : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [Fintype I]
    (π : C →ₐc[ℂ] B) (c : TauCeti.Comodule ℂ C X)
    (d : TauCeti.Comodule ℂ B X) (e : TauCeti.Comodule ℂ B Y)
    (i : Y →ₗ[ℂ] X) (hd : d = corestrictRationalComodule π.toCoalgHom c)
    (he : (i.rTensor B).comp e.coact = d.coact.comp i)
    (A : Matrix I I C) (D : Matrix I I B) (m : X → Matrix I I ℂ)
    (hD : D = A.map π.toAlgHom)
    (hm : ∀ (u : WithConv (C →ₐ[ℂ] ℂ)) (x : X), m (atPoint u.ofConv c x) =
      A.map u.ofConv * m x * A.map (u⁻¹).ofConv)
    (k : WithConv (B →ₐ[ℂ] ℂ)) (z : Y) :
    m (i (atPoint k.ofConv e z)) = D.map k.ofConv * m (i z) * D.map (k⁻¹).ofConv := by
  let f : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (C →ₐ[ℂ] ℂ) := pointPullback π
  have hv : i (atPoint k.ofConv e z) = atPoint (f k).ofConv c (i z) := by
    rw [← atPoint_natural k.ofConv (c := e) (d := d) i he z,hd]
    exact pairCoordinate_corestrict_atPoint π c k.ofConv (i z)
  have h (u : WithConv (B →ₐ[ℂ] ℂ)) : A.map (f u).ofConv = D.map u.ofConv := by
    rw [hD,Matrix.map_map]
    rfl
  rw [hv,hm,← map_inv f k,h,h]

end ClassicalFPP.SectionFour
