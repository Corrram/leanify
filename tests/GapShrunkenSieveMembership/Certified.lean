import GapShrunkenSieveMembership.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShrunkenSieveMembership.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShrunkenSieveMembership "article.tex" using GapShrunkenSieveMembership.Proofs
