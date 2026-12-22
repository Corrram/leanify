import GapUnblockJB530.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB530.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB530 "article.tex" using GapUnblockJB530.Proofs
