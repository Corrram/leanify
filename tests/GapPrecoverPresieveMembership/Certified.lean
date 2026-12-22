import GapPrecoverPresieveMembership.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrecoverPresieveMembership.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrecoverPresieveMembership "article.tex" using GapPrecoverPresieveMembership.Proofs
