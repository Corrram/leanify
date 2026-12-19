import GapUnblockJB393.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB393.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB393 "article.tex" using GapUnblockJB393.Proofs
