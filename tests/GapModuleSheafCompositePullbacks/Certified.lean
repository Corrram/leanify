import GapModuleSheafCompositePullbacks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleSheafCompositePullbacks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleSheafCompositePullbacks "article.tex" using GapModuleSheafCompositePullbacks.Proofs
