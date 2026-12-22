import GapUnblockJB204.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB204.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB204 "article.tex" using GapUnblockJB204.Proofs
