import GapPermutedArguments.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPermutedArguments.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPermutedArguments "article.tex" using GapPermutedArguments.Proofs
