import ClassicalFPP.SectionFiveQuaternionicCompactDirectSum

/-! The concrete diagonal compact subgroup for the residual quaternionic standard module. -/

noncomputable section

namespace ClassicalFPP.SectionFive

/-- Independent quaternionic isometries on the coordinate lines act by
their direct sum on the original compact quaternionic space. -/
def quaternionicCompactLines : (s : ℕ) →
    (Fin s → endQuaternionUnitaryGroup 1) →* endQuaternionUnitaryGroup s
  | 0 => 1
  | s + 1 =>
    let head : (Fin (s + 1) → endQuaternionUnitaryGroup 1) →*
        (Fin s → endQuaternionUnitaryGroup 1) :=
      { toFun := fun g i ↦ g i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let last : (Fin (s + 1) → endQuaternionUnitaryGroup 1) →*
        endQuaternionUnitaryGroup 1 :=
      { toFun := fun g ↦ g (Fin.last s)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    (quaternionicCompactDirectSum s 1).comp
      (((quaternionicCompactLines s).comp head).prod last)

theorem quaternionicCompactLines_injective (s : ℕ) :
    Function.Injective (quaternionicCompactLines s) := by
  induction s with
  | zero => intro g h _; exact Subsingleton.elim g h
  | succ s ih =>
    intro g h he
    have hp := quaternionicCompactDirectSum_injective s 1 he
    have hhead := ih (congrArg Prod.fst hp)
    have hlast := congrArg Prod.snd hp
    funext i
    exact Fin.lastCases hlast (fun j ↦ congrFun hhead j) i

/-- The compact diagonal embedding for `Sp(s+m,s)`: a tuple of line
isometries acts on the first `s` coordinates of the first factor and on
all coordinates of the second factor; the remaining `m` coordinates
carry the independent compact factor. -/
def quaternionicResidualCompactEmbedding (s m : ℕ) :
    ((Fin s → endQuaternionUnitaryGroup 1) × endQuaternionUnitaryGroup m) →*
      (endQuaternionUnitaryGroup (s + m) × endQuaternionUnitaryGroup s) :=
  ((quaternionicCompactDirectSum s m).comp
    ((quaternionicCompactLines s).prodMap (MonoidHom.id _))).prod
      ((quaternionicCompactLines s).comp (MonoidHom.fst _ _))

theorem quaternionicResidualCompactEmbedding_injective (s m : ℕ) :
    Function.Injective (quaternionicResidualCompactEmbedding s m) := by
  intro g h he
  have hp := quaternionicCompactDirectSum_injective s m (congrArg Prod.fst he)
  change (quaternionicCompactLines s g.1, g.2) = (quaternionicCompactLines s h.1, h.2) at hp
  have hm : g.2 = h.2 := congrArg
    (fun z : endQuaternionUnitaryGroup s × endQuaternionUnitaryGroup m ↦ z.2) hp
  exact Prod.ext
    (quaternionicCompactLines_injective s (congrArg Prod.fst hp))
    hm

/-- The diagonal compact subgroup is the image of the preceding faithful
homomorphism in the original compact product. -/
def quaternionicResidualCompactSubgroup (s m : ℕ) :
    Subgroup (endQuaternionUnitaryGroup (s + m) × endQuaternionUnitaryGroup s) :=
  (quaternionicResidualCompactEmbedding s m).range

end ClassicalFPP.SectionFive
