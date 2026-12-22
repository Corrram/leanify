import GapCommutativeMonoidDiagrams.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCommutativeMonoidDiagrams.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCommutativeMonoidDiagrams "article.tex" using GapCommutativeMonoidDiagrams.Proofs
