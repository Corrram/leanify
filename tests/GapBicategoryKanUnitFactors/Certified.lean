import GapBicategoryKanUnitFactors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryKanUnitFactors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryKanUnitFactors "article.tex" using GapBicategoryKanUnitFactors.Proofs
