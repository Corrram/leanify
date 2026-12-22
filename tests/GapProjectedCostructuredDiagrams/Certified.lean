import GapProjectedCostructuredDiagrams.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProjectedCostructuredDiagrams.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProjectedCostructuredDiagrams "article.tex" using GapProjectedCostructuredDiagrams.Proofs
