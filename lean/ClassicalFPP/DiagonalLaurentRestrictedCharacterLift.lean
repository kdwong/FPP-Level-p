import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Character lifting for an original rational representation restricted to a subgroup. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

/-- A torus character in a surjective subgroup quotient lifts to the
original representation. The torus restriction is identified with the
original subgroup points, and the image of the vector is preserved. -/
theorem diagonalLaurent_lift_restricted_character
    (n : ℕ) {A B V W : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (r : A →ₐc[ℂ] B) (φ : A →ₐc[ℂ] DiagonalLaurentCoordinate (Fin n))
    (p : (Fin n → ℂˣ) → B →ₐ[ℂ] ℂ)
    (hφ : ∀ z, (SectionFour.diagonalLaurentEvaluation n z).comp φ.toAlgHom =
      (p z).comp r.toAlgHom)
    (c : TauCeti.Comodule ℂ A V) (e : TauCeti.Comodule ℂ B W) :
    letI := corestrictRationalComodule r.toCoalgHom c
    letI := e
    ∀ (f : Hom ℂ B V W), Function.Surjective f.toLinearMap →
      ∀ (χ : (Fin n → ℂˣ) → ℂ) (w : W), w ≠ 0 →
        (∀ z, atPoint (p z) e w = χ z • w) →
      ∃ v : V, v ≠ 0 ∧ f.toLinearMap v = w ∧
        ∀ z, atPoint ((p z).comp r.toAlgHom) c v = χ z • v := by
  letI := corestrictRationalComodule r.toCoalgHom c
  letI := e
  intro f hf χ w hw hχ
  let t := corestrictRationalComodule φ.toCoalgHom c
  have ht (z : Fin n → ℂˣ) (v : V) :
      atPoint (SectionFour.diagonalLaurentEvaluation n z) t v =
        atPoint ((p z).comp r.toAlgHom) c v :=
    (SectionFour.pairCoordinate_corestrict_atPoint φ c
      (SectionFour.diagonalLaurentEvaluation n z) v).trans
        (congrArg (fun q ↦ atPoint q c v) (hφ z))
  have hcomm (z : Fin n → ℂˣ) (v : V) :
      f.toLinearMap (atPoint (SectionFour.diagonalLaurentEvaluation n z) t v) =
        atPoint (p z) e (f.toLinearMap v) :=
    (congrArg f.toLinearMap (ht z v)).trans
      ((congrArg f.toLinearMap
        (SectionFour.pairCoordinate_corestrict_atPoint r c (p z) v).symm).trans
          (atPoint_natural (p z) f.toLinearMap f.map_coact v).symm)
  obtain ⟨v, hv, htor⟩ := diagonalLaurent_lift_character n t
    (fun z ↦ atPoint (p z) e) f.toLinearMap hcomm χ w hχ (hf w)
  exact ⟨v, fun hz ↦ hw (hv.symm.trans ((congrArg f.toLinearMap hz).trans f.toLinearMap.map_zero)),
    hv, fun z ↦ (ht z v).symm.trans (htor z)⟩

end ClassicalFPP
