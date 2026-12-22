import GapUnblockJB923.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB923.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB923 "article.tex" using GapUnblockJB923.Proofs
