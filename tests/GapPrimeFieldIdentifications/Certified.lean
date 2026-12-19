import GapPrimeFieldIdentifications.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrimeFieldIdentifications.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrimeFieldIdentifications "article.tex" using GapPrimeFieldIdentifications.Proofs
