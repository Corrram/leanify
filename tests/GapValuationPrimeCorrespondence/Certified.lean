import GapValuationPrimeCorrespondence.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapValuationPrimeCorrespondence.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapValuationPrimeCorrespondence "article.tex" using GapValuationPrimeCorrespondence.Proofs
