import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.RationalComoduleCorestrictionSubmodule
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Coefficient transport for associated original split parabolics. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option autoImplicit false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The compact coaction identity after applying the inverse change
of coordinates to its second tensor factor. -/
private theorem associatedLevi_inverse_coaction
    {U V B C : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (α : B →ₗ[ℂ] C) (β : C →ₗ[ℂ] B) (hβα : β.comp α = LinearMap.id)
    (m : U →ₗ[ℂ] V) (x : U ⊗[ℂ] B) (y : V ⊗[ℂ] C)
    (hy : y = TensorProduct.map m LinearMap.id (TensorProduct.map LinearMap.id α x)) :
    TensorProduct.map LinearMap.id β y = TensorProduct.map m LinearMap.id x := by
  rw [hy, TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id,
    TensorProduct.map_map, LinearMap.comp_id, hβα]

/-- Compatibility of Levi inclusions is preserved by composing the
specified coordinate maps. -/
private theorem associatedLevi_inclusion_generic
    {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (f : B →ₐc[ℂ] C) (hf : f.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion) :
    j.comp Q'.inclusion = (coordinateRestrictedPair Q f).inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.val_injective
  have hD : coordinateTangentMap r' D = coordinateTangentMap r (coordinateTangentMap f D) :=
    (congrArg (fun k : A →ₐc[ℂ] C ↦ coordinateTangentMap k D) hf).symm.trans
      (LieHom.congr_fun (coordinateTangentMap_comp r f) D)
  exact (LieHom.congr_fun hj (Q'.inclusion D)).trans
    ((LieHom.congr_fun hQ' D).trans
      ((congrArg P.inclusion hD).trans (LieHom.congr_fun hQ (coordinateTangentMap f D)).symm))

section Complexified

variable {A₀ B₀ C₀ : CommHopfAlgCat.{0} ℝ}
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ℂ ⊗[ℝ] B₀
local notation "C" => ℂ ⊗[ℝ] C₀

-- Use the same complexified coordinate algebras as the split Levi pairs.
set_option maxHeartbeats 900000 in
private def associatedLeviTransport_generic {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [ρQ' : Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (f : B →ₐc[ℂ] C) (hf : f.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) :
    Representations.{0} Q ⥤ Representations.{0} Q' := by
  let _ : Module.Flat ℂ C :=
    @Module.Flat.of_free ℂ C _ _ _ (Module.Free.of_divisionRing ℂ C)
  let Qf := coordinateRestrictedPair Q f
  have hinc : j.comp Q'.inclusion = Qf.inclusion :=
    associatedLevi_inclusion_generic P L L' Q Q' r r' f hf j hj hQ hQ'
  have hadj : (j.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      Qf.adjoint.coact.comp j.toLinearMap := by
    apply LinearMap.ext
    intro X
    have hFull := (corestrictRationalComodule_comp r f P.adjoint).trans
      (congrArg (fun k : A →ₐc[ℂ] C ↦ corestrictRationalComodule k.toCoalgHom P.adjoint) hf)
    have he : (L.incl.toLinearMap.rTensor C).comp Qf.adjoint.coact =
        (corestrictRationalComodule r'.toCoalgHom P.adjoint).coact.comp L.incl.toLinearMap := by
      rw [← hFull]
      let d := corestrictRationalComodule r.toCoalgHom P.adjoint
      let _ := Q.adjoint
      let _ := d
      let i : Hom ℂ B L g := ⟨L.incl.toLinearMap, hAdj⟩
      let _ := corestrictRationalComodule f.toCoalgHom Q.adjoint
      let _ := corestrictRationalComodule f.toCoalgHom d
      exact (corestrictHom f.toCoalgHom i).map_coact
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := C) L.incl.toLinearMap
      Subtype.val_injective
    change L.incl.toLinearMap.rTensor C (j.toLinearMap.rTensor C (Q'.adjoint.coact X)) =
      L.incl.toLinearMap.rTensor C (Qf.adjoint.coact (j X))
    have hlin : L.incl.toLinearMap.comp j.toLinearMap = L'.incl.toLinearMap :=
      congrArg (fun k : L' →ₗ⁅ℂ⁆ g ↦ k.toLinearMap) hj
    rw [← LinearMap.rTensor_comp_apply, hlin]
    have hX := congrArg (corestrictRationalComodule r'.toCoalgHom P.adjoint).coact
      (LieHom.congr_fun hj X)
    exact (LinearMap.congr_fun hAdj' X).trans (hX.symm.trans (LinearMap.congr_fun he (j X)).symm)
  exact pairCoordinateTransportFunctor Q Q' f j (fun D ↦ LieHom.congr_fun hinc D)
    (fun k z ↦ by
      rw [← pairCoordinate_corestrict_atPoint]
      exact (atPoint_natural k (c := Q'.adjoint) (d := Qf.adjoint)
        j.toLinearMap hadj z).symm) ρQ'.separates

set_option maxHeartbeats 900000 in
private abbrev associatedLeviFibre_generic {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (f : B →ₐc[ℂ] C) (hf : f.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) (X : Representations.{0} Q) :
    ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' f hf j hj hQ hQ' hAdj hAdj').obj X).V ≃ₗ[ℂ] X.V :=
  LinearEquiv.refl ℂ X.V

set_option maxHeartbeats 900000 in
private theorem associatedLevi_coaction_generic {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (f : B →ₐc[ℂ] C) (hf : f.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) (X : Representations.{0} Q) :
    ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' f hf j hj hQ hQ' hAdj hAdj').obj X).coaction =
      corestrictRationalComodule f.toCoalgHom X.coaction := by
  dsimp only [associatedLeviTransport_generic, pairCoordinateTransportFunctor]
  apply pairCoordinateTransport_coaction

set_option maxHeartbeats 900000 in
private theorem associatedLevi_atPoint_generic {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (f : B →ₐc[ℂ] C) (hf : f.comp r = r')
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) (X : Representations.{0} Q)
    (k : C →ₐ[ℂ] ℂ) (z : X.V) :
    (associatedLeviFibre_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
        P L L' Q Q' r r' f hf j hj hQ hQ' hAdj hAdj' X).symm
      (atPoint (k.comp f.toAlgHom) X.coaction z) = atPoint k
      ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
        P L L' Q Q' r r' f hf j hj hQ hQ' hAdj hAdj').obj X).coaction ((associatedLeviFibre_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
        P L L' Q Q' r r' f hf j hj hQ hQ' hAdj hAdj' X).symm z) :=
  by
    rw [associatedLevi_coaction_generic]
    exact (pairCoordinate_corestrict_atPoint f X.coaction k z).symm

-- State the two intertwining conditions on the common vector spaces
-- before specializing the pair or its coordinate algebra.
set_option maxHeartbeats 900000 in
private abbrev associatedLevi_inverse_relation {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (e : B ≃ₐc[ℂ] C)
    (he : e.toBialgHom.comp r = r') (he' : e.symm.toBialgHom.comp r' = r)
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (k : L →ₗ⁅ℂ⁆ L') (hk : L'.incl.comp k = L.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) : Prop :=
  ∀ (X : Representations.{0} Q) (Y : Representations.{0} Q') (m : X.V →ₗ[ℂ] Y.V)
    (_hm : ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' e.toBialgHom he j hj hQ hQ' hAdj hAdj').obj X).Intertwines Y m),
    X.Intertwines ((associatedLeviTransport_generic (A₀ := A₀) (B₀ := C₀) (C₀ := B₀)
      P L' L Q' Q r' r e.symm.toBialgHom he' k hk hQ' hQ hAdj' hAdj).obj Y) m

set_option maxHeartbeats 900000 in
private theorem associatedLevi_inverse_generic {g : Type}
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [P.Presentation]
    (L L' : LieSubalgebra ℂ g) (Q : GKCoordinates B L) [Q.Presentation] (Q' : GKCoordinates C L') [Q'.Presentation]
    (r : A →ₐc[ℂ] B) (r' : A →ₐc[ℂ] C) (e : B ≃ₐc[ℂ] C)
    (he : e.toBialgHom.comp r = r') (he' : e.symm.toBialgHom.comp r' = r)
    (j : L' →ₗ⁅ℂ⁆ L) (hj : L.incl.comp j = L'.incl)
    (k : L →ₗ⁅ℂ⁆ L') (hk : L'.incl.comp k = L.incl)
    (hQ : L.incl.comp Q.inclusion = (coordinateRestrictedPair P r).inclusion)
    (hQ' : L'.incl.comp Q'.inclusion = (coordinateRestrictedPair P r').inclusion)
    (hAdj : (L.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      (coordinateRestrictedPair P r).adjoint.coact.comp L.incl.toLinearMap)
    (hAdj' : (L'.incl.toLinearMap.rTensor C).comp Q'.adjoint.coact =
      (coordinateRestrictedPair P r').adjoint.coact.comp L'.incl.toLinearMap) :
    associatedLevi_inverse_relation (A₀ := A₀) (B₀ := B₀) (C₀ := C₀)
      P L L' Q Q' r r' e he he' j hj k hk hQ hQ' hAdj hAdj' := by
  intro X Y m hm
  let α := e.toBialgHom.toCoalgHom.toLinearMap
  let β := e.symm.toBialgHom.toCoalgHom.toLinearMap
  have hβα : β.comp α = LinearMap.id := LinearMap.ext e.symm_apply_apply
  constructor
  · intro x v
    have hx : j (k x) = x :=
      Subtype.ext ((LieHom.congr_fun hj (k x)).trans (LieHom.congr_fun hk x))
    exact (congrArg (fun y : L ↦ m (X.action y v)) hx.symm).trans (hm.1 (k x) v)
  · have hm' := hm.2
    unfold Representations.coact at hm' ⊢
    rw [associatedLevi_coaction_generic] at hm' ⊢
    exact LinearMap.ext fun v ↦ associatedLevi_inverse_coaction α β hβα m
      (X.coact v) (Y.coact (m v)) (LinearMap.congr_fun hm' v)

end Complexified

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (d c : Fin n → ℝ)

local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "P" => originalSymplecticCartanPair n
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "L'" => lemma47OriginalSplitLeviLie n c
local notation "Q" => lemma47SplitLeviPair d
local notation "Q'" => lemma47SplitLeviPair c
local notation "r" => lemma47SplitCompactComplexRestriction d
local notation "r'" => lemma47SplitCompactComplexRestriction c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (h : ∀ i j : Fin n ⊕ Fin n, w d i = w d j ↔ w c i = w c j)

/-- The Levi identification of associated split flags is the identity
in the original ambient Lie algebra. -/
def lemma47AssociatedLeviLieMap : L' →ₗ⁅ℂ⁆ L :=
  LieSubalgebra.inclusion (le_of_eq (lemma47OriginalSplitLeviLie_eq_of_same_blocks n d c h).symm)

/-- On the intersection of two associated parabolics their Levi
projections agree in the common Levi. -/
theorem lemma47AssociatedLevi_projection
    (X : lemma47OriginalSplitParabolicLie n d) (Y : lemma47OriginalSplitParabolicLie n c)
    (hXY : X.val = Y.val) :
    lemma47AssociatedLeviLieMap d c h (lemma47OriginalSplitLeviProjection n c Y) =
      lemma47OriginalSplitLeviProjection n d X := by
  let e := symplecticComplexification (I := Fin n)
  apply Subtype.ext
  apply e.injective
  let X' : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨e X.val, X.property⟩
  let Y' : lemma47SplitParabolicMatrixLie (S := ℂ) c := ⟨e Y.val, Y.property⟩
  change e (e.symm (lemma47SplitLeviProjection c Y').val) =
    e (e.symm (lemma47SplitLeviProjection d X').val)
  rw [e.apply_symm_apply, e.apply_symm_apply]
  apply Subtype.ext
  ext i j
  change (if w c i = w c j then (e Y.val).val i j else 0) =
    (if w d i = w d j then (e X.val).val i j else 0)
  rw [hXY]
  by_cases hij : w d i = w d j
  · simp only [hij, (h i j).mp hij, if_true]
  · have hc : w c i ≠ w c j := fun hc ↦ hij ((h i j).mpr hc)
    simp only [hij, hc, if_false]

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d) →ₐc[ℂ]
    (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c))
  (hf : f.comp (lemma47SplitCompactComplexRestriction d) = lemma47SplitCompactComplexRestriction c)

local notation "J" => lemma47AssociatedLeviLieMap d c h

set_option maxHeartbeats 900000 in
/-- Carry the inducing module along the specified Levi identification
between associated parabolics. It retains the carrier and the actions
of the original Levi, transported along the two coordinate maps. -/
def lemma47AssociatedLeviTransport : Representations.{0} Q ⥤ Representations.{0} Q' := by
  have hj : (L).incl.comp (J) = (L').incl := LieHom.ext fun _ ↦ rfl
  exact associatedLeviTransport_generic (A₀ := compactSymplecticCoordinateAlgebra n)
    (B₀ := lemma47SplitCompactCoordinate d) (C₀ := lemma47SplitCompactCoordinate c)
    («g» := g) (P).pairCoordinates (L) (L') (Q) (Q')
    (r) (r') f hf (J) hj (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_inclusion c)
    (lemma47SplitLeviPair_adjoint d) (lemma47SplitLeviPair_adjoint c)

/-- The canonical identification of the two underlying spaces is the identity. -/
abbrev lemma47AssociatedLeviFibre (X : Representations.{0} Q) :
    ((lemma47AssociatedLeviTransport d c h f hf).obj X).V ≃ₗ[ℂ] X.V := by
  have hj : (L).incl.comp (J) = (L').incl := LieHom.ext fun _ ↦ rfl
  exact associatedLeviFibre_generic (A₀ := compactSymplecticCoordinateAlgebra n)
    (B₀ := lemma47SplitCompactCoordinate d) (C₀ := lemma47SplitCompactCoordinate c)
    («g» := g) (P).pairCoordinates (L) (L') (Q) (Q')
    (r) (r') f hf (J) hj (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_inclusion c)
    (lemma47SplitLeviPair_adjoint d) (lemma47SplitLeviPair_adjoint c) X

/-- The compact action of an associated Levi at a point is the original
action evaluated at the image of that point under the coordinate map. -/
theorem lemma47AssociatedLevi_atPoint (X : Representations.{0} Q)
    (k : C →ₐ[ℂ] ℂ) (z : X.V) :
    (lemma47AssociatedLeviFibre d c h f hf X).symm (atPoint (k.comp f.toAlgHom) X.coaction z) =
      atPoint k ((lemma47AssociatedLeviTransport d c h f hf).obj X).coaction
        ((lemma47AssociatedLeviFibre d c h f hf X).symm z) := by
  have hj : (L).incl.comp (J) = (L').incl := LieHom.ext fun _ ↦ rfl
  exact associatedLevi_atPoint_generic (A₀ := compactSymplecticCoordinateAlgebra n)
    (B₀ := lemma47SplitCompactCoordinate d) (C₀ := lemma47SplitCompactCoordinate c)
    («g» := g) (P).pairCoordinates (L) (L') (Q) (Q')
    (r) (r') f hf (J) hj (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_inclusion c)
    (lemma47SplitLeviPair_adjoint d) (lemma47SplitLeviPair_adjoint c) X k z

/-- The inverse compact identification carries the target restriction
back to the source restriction. -/
theorem lemma47AssociatedLevi_inverse_compact
    (e : B ≃ₐc[ℂ] C) (he : e.toBialgHom.comp r = r') :
    e.symm.toBialgHom.comp r' = r := by
  apply DFunLike.ext
  intro x
  exact (congrArg e.symm (DFunLike.congr_fun he x)).symm.trans (e.symm_apply_apply (r x))

set_option maxHeartbeats 900000 in
/-- An intertwiner after transporting the source is equivalently an
intertwiner before transport with the target transported back. The
linear map is the same in both statements. -/
theorem lemma47AssociatedLeviTransport_intertwines_inverse
    (e : B ≃ₐc[ℂ] C) (he : e.toBialgHom.comp r = r') :
    associatedLevi_inverse_relation (A₀ := compactSymplecticCoordinateAlgebra n)
      (B₀ := lemma47SplitCompactCoordinate d) (C₀ := lemma47SplitCompactCoordinate c)
      («g» := g) (P).pairCoordinates (L) (L') (Q) (Q')
      (r) (r') e he (lemma47AssociatedLevi_inverse_compact d c e he)
      (J) (LieHom.ext fun _ ↦ rfl)
      (lemma47AssociatedLeviLieMap c d (fun i j ↦ (h i j).symm)) (LieHom.ext fun _ ↦ rfl)
      (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_inclusion c)
      (lemma47SplitLeviPair_adjoint d) (lemma47SplitLeviPair_adjoint c) :=
  associatedLevi_inverse_generic (A₀ := compactSymplecticCoordinateAlgebra n)
    (B₀ := lemma47SplitCompactCoordinate d) (C₀ := lemma47SplitCompactCoordinate c)
    («g» := g) (P).pairCoordinates (L) (L') (Q) (Q')
    (r) (r') e he (lemma47AssociatedLevi_inverse_compact d c e he)
    (J) (LieHom.ext fun _ ↦ rfl)
    (lemma47AssociatedLeviLieMap c d (fun i j ↦ (h i j).symm)) (LieHom.ext fun _ ↦ rfl)
    (lemma47SplitLeviPair_inclusion d) (lemma47SplitLeviPair_inclusion c)
    (lemma47SplitLeviPair_adjoint d) (lemma47SplitLeviPair_adjoint c)

/-- The ordinary algebraic induction attached to an associated split
flag, with its specified coefficient in the original common Levi. -/
def lemma47AssociatedParabolicInduction
    (χ : PairCharacter (lemma47SplitParabolicPair c)) :
    Representations.{0} Q ⥤ Representations.{0} (P).pairCoordinates :=
  lemma47AssociatedLeviTransport d c h f hf ⋙
    (lemma47SplitNormalizedData c).parameterFunctor χ (P).preservesBracket

end ClassicalFPP.SectionFour
