import Leanify.Denote
import BracketPowers.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements BracketPowers "article.tex"

namespace BracketPowers.Stated
open Leanify.Types

example : claim0 = (∀ (R : Type) [CommRing R] (x y : R), x * (y + 1) ^ 2 = x * y ^ 2 + 2 * x * y + x) := rfl
example : claim1 = (∀ (R : Type) [CommRing R] (x y : R), (x * (y + 1)) ^ 2 = x ^ 2 * (y + 1) ^ 2) := rfl
example : claim2 = (∀ (R : Type) [CommRing R] (x y : R), x * (x * (y + 1)) ^ 2 = x ^ 3 * (y + 1) ^ 2) := rfl
example : claim9 = (∀ (G : Type) [Group G] (a b : G), a * (b * a)⁻¹ = b⁻¹) := rfl
example : claim10 = (∀ (G : Type) [Group G] (a b : G), (a * (b * a))⁻¹ = (b * a)⁻¹ * a⁻¹) := rfl
example : claim12 = (∀ (R : Type) [CommRing R] (f : R → R) (x y : R), f x = y →
    f x * (x + y) ^ 2 = y * (x + y) ^ 2) := rfl
example : claim13 = (∀ (R : Type) [CommRing R] (p : Polynomial R) (x y : R), p.eval x = y → p.eval x ^ 2 = y ^ 2) := rfl

end BracketPowers.Stated
