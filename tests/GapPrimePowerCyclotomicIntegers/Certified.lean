import GapPrimePowerCyclotomicIntegers.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrimePowerCyclotomicIntegers.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrimePowerCyclotomicIntegers "article.tex" using GapPrimePowerCyclotomicIntegers.Proofs
