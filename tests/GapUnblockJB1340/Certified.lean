import GapUnblockJB1340.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1340.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1340 "article.tex" using GapUnblockJB1340.Proofs
