import MathlibGapMain
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Seq.Defs

/-! Regression checks for the Mathlib inventory. Run after building `mathlibgap`. -/
open Lean MathlibGap

inductive HelperCheck where
  | left (x : Nat)
  | right (x : Bool)
namespace Misleading
def ctorIdx : Nat := 0
def noConfusionType : Type := Nat
def ctorElimType : Type := Nat
def brecOn.go : Nat := 0
end Misleading
run_cmd do
  let env ← getEnv
  for n in [``HelperCheck.ctorIdx, ``HelperCheck.noConfusionType, ``HelperCheck.ctorElimType] do
    unless inductiveHelper env n do throwError "missed {n}"
  for n in [``Misleading.ctorIdx, ``Misleading.noConfusionType, ``Misleading.ctorElimType, ``Misleading.brecOn.go, ``HelperCheck, ``HelperCheck.left] do
    if inductiveHelper env n then throwError "false positive {n}"

structure ExpressionRecord where
  model : Lean.Expr

structure OrdinaryRecord where
  model : Nat

run_cmd do
  let env ← getEnv
  for (n, kind) in [(``ExpressionRecord, "metaprogram"), (``ExpressionRecord.model, "metaprogram"),
      (``OrdinaryRecord, ""), (``OrdinaryRecord.model, ""), (``Stream'.Seq.toMLList, "unsafe"),
      (``Stream'.Seq.ofMLList, "")] do
    let some ci := env.find? n | throwError "missing {n}"
    unless implementationKind env ci == kind do throwError "wrong classification for {n}"

def withFunction (f : CircleDeg1Lift) : ℝ → ℝ := f
def withSet (s : UpperSet ℕ) : Set ℕ := s
abbrev withInstance := CircleDeg1Lift.instFunLikeReal
def withProjection := @DFunLike.coe CircleDeg1Lift ℝ (fun _ => ℝ) CircleDeg1Lift.instFunLikeReal
run_cmd do
  let env ← getEnv
  let fields := fun n inst => coeFields env ((env.find? n).bind (·.value?)).get! inst
  unless (fields `withFunction `CircleDeg1Lift.instFunLikeReal).contains `CircleDeg1Lift.toOrderHom do throwError "function"
  unless (fields `withSet `UpperSet.instSetLike).contains `UpperSet.carrier do throwError "set"
  for n in [`withInstance, `withProjection, `withSet] do
    unless (fields n `CircleDeg1Lift.instFunLikeReal).isEmpty do throwError "unused instance at {n}"

run_cmd do
  let hints := registeredUnificationHints (← getEnv)
  unless hints.contains `CategoryTheory.yoneda_obj_obj_eq_hom do
    throwError "expected the registered Yoneda unification hint"
  if hints.contains `CategoryTheory.yoneda then
    throwError "the Yoneda functor is mathematical data"

run_cmd do
  let names := (identifiers "example : A := Leanify.Types.Map₂Property\nexample : B := Leanify.Types.ι'").map Prod.snd
  unless names.contains "Leanify.Types.Map₂Property" && names.contains "Leanify.Types.ι'" do
    throwError "expected complete Lean identifiers"
  if names.contains "Leanify.Types.Map" then
    throwError "a prefix of a model identifier is not a reference"

run_cmd do
  let env ← getEnv
  let parent := fun n => (env.find? n).bind (dataConstructorParent? env)
  unless parent `HelperCheck.left == some `HelperCheck do
    throwError "expected the constructor of a data type"
  for n in [`True.intro, `Eq.refl, `HelperCheck] do
    if (parent n).isSome then throwError "expected no data constructor for {n}"
