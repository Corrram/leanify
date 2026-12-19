import GapUnblockJB982.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB982.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB982 "article.tex" using GapUnblockJB982.Proofs
