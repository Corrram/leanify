import GapUnblockJB35.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB35.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB35 "article.tex" using GapUnblockJB35.Proofs
