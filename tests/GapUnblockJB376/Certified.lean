import GapUnblockJB376.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB376.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB376 "article.tex" using GapUnblockJB376.Proofs
