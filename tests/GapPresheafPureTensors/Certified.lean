import GapPresheafPureTensors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPresheafPureTensors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPresheafPureTensors "article.tex" using GapPresheafPureTensors.Proofs
