import Leanify.Vocab

/-! The kernel checks that grouping constructors preserves entry order, repetitions,
empty groups, and a type mentioning two constructors. -/
namespace PairIndexTest
open Leanify

private def noun (ty : Ty) : Noun := { (default : Noun) with ty }
private def entries : Generic :=
  { nouns := [noun (.tcon 300), noun (.tapp (.tcon 1) (.tcon 300)), noun (.tcon 2),
              noun (.tcon 1)] }
private def keys : List Nat := [300, 1, 1, 3, 5, 6, 8, 2, 0, 7, 300]
private def prepared : Generic := { entries with info := some entries.infoOf }

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
example : (entries.partsOf keys).pairs.map (fun p => (p.1, p.2.nouns)) =
    keys.map (fun c => (c, (prepared.about c).nouns)) := by rfl

example : (prepared.aboutAny [1, 300, 1]).nouns =
    [noun (.tcon 300), noun (.tapp (.tcon 1) (.tcon 300)), noun (.tcon 1)] := by rfl

example : (prepared.aboutAny []).nouns = [] := by rfl
end PairIndexTest
