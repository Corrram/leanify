import GapUnblockJB680.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB680.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB680 "article.tex" using GapUnblockJB680.Proofs
