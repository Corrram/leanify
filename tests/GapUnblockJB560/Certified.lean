import GapUnblockJB560.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB560.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB560 "article.tex" using GapUnblockJB560.Proofs
