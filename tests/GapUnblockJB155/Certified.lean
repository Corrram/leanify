import GapUnblockJB155.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB155.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB155 "article.tex" using GapUnblockJB155.Proofs
