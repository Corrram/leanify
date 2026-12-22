import GapTypeParallelDiagrams.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTypeParallelDiagrams.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTypeParallelDiagrams "article.tex" using GapTypeParallelDiagrams.Proofs
