import GapRestrictedCommaForget.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedCommaForget.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedCommaForget "article.tex" using GapRestrictedCommaForget.Proofs
