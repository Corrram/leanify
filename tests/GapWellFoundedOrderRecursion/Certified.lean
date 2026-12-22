import GapWellFoundedOrderRecursion.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWellFoundedOrderRecursion.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWellFoundedOrderRecursion "article.tex" using GapWellFoundedOrderRecursion.Proofs
