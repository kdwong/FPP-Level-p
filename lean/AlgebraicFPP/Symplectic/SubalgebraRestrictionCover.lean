import AlgebraicFPP.AlgebraicCover

/-! Coverings between two descriptions of a common subalgebra.
Both compact actions are induced by an action on the ambient algebra. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.Regrading

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

theorem coordinates_mono {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    (p : D →ₐc[ℂ] A) (q : D →ₐc[ℂ] B) (f : B →ₐc[ℂ] A) (r : A →ₐc[ℂ] B)
    (hq : Function.Surjective q) (hf : f.comp q = p) (hr : r.comp p = q) :
    Function.Injective f := by
  have he : Function.LeftInverse r f := by
    intro z
    obtain ⟨x,rfl⟩ := hq z
    exact (congrArg r (DFunLike.congr_fun hf x)).trans (DFunLike.congr_fun hr x)
  exact he.injective

variable (L M : LieSubalgebra ℂ g) (P : GKCoordinates A L) (Q : GKCoordinates B M)
  (U : GKCoordinates A g) (φ : B →ₐc[ℂ] A)

def sameLie (h : L ≤ M) (k : M ≤ L) : L ≃ₗ⁅ℂ⁆ M :=
  LieEquiv.ofBijective (LieSubalgebra.inclusion h)
    ⟨fun _ _ he ↦ Subtype.ext (congrArg (fun z : M ↦ z.val) he),fun y ↦ ⟨⟨y.val,k y.property⟩,rfl⟩⟩

def sameCover (h : L ≤ M) (k : M ≤ L) (hi : Function.Injective φ)
    (hp : AlgebraicPointsSeparate A)
    (hP : L.incl.comp P.inclusion = U.inclusion)
    (hQ : M.incl.comp (coordinateRestrictedPair Q φ).inclusion = U.inclusion)
    (hL : (L.incl.toLinearMap.rTensor A).comp P.adjoint.coact =
      U.adjoint.coact.comp L.incl.toLinearMap)
    (hM : (M.incl.toLinearMap.rTensor A).comp (coordinateRestrictedPair Q φ).adjoint.coact =
      U.adjoint.coact.comp M.incl.toLinearMap) : AlgebraicCover Q P where
  coordinates := φ
  injective := hi
  points := hp
  lie := sameLie L M h k
  inclusion z := Subtype.ext (DFunLike.congr_fun (hP.trans hQ.symm) z)
  adjoint p z := by
    have h₁ := atPoint_natural p (c := P.adjoint) (d := U.adjoint) L.incl.toLinearMap hL z
    have h₂ := atPoint_natural p (c := (coordinateRestrictedPair Q φ).adjoint)
      (d := U.adjoint) M.incl.toLinearMap hM (sameLie L M h k z)
    change atPoint p U.adjoint z.val =
      (atPoint p (corestrictRationalComodule φ.toCoalgHom Q.adjoint) (sameLie L M h k z)).val at h₂
    rw [pairCoordinate_corestrict_atPoint] at h₂
    exact Subtype.ext (h₁.symm.trans h₂)

end ClassicalFPP.SectionFour.Regrading
