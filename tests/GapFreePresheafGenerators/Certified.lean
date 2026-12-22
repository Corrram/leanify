import GapFreePresheafGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreePresheafGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreePresheafGenerators "article.tex" using GapFreePresheafGenerators.Proofs
