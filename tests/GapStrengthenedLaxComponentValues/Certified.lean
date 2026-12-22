import GapStrengthenedLaxComponentValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStrengthenedLaxComponentValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStrengthenedLaxComponentValues "article.tex" using GapStrengthenedLaxComponentValues.Proofs
