use serde_json::{Value,json};
use std::{io::Write, path::Path, process::{Command, Stdio}};

pub fn consume(checkout: &Path, receipts: &Path) -> Result<(),Box<dyn std::error::Error>> {
    let checkout = checkout.to_str().ok_or("checkout")?;
    let package = receipts.to_str().ok_or("receipts")?;
    let exe = env!("CARGO_BIN_EXE_custom-ir");
    let run = |command: &str,symbol:&str,args:&[&str]| -> Result<Value,Box<dyn std::error::Error>> {
        let output = Command::new(exe).args([command,"--real","--checkout",checkout,"--symbol",symbol,"--project",package,"--format","json"]).args(args).output()?;
        assert_eq!(output.status.code(),Some(if command=="why" {0} else {2}),"{} {}",String::from_utf8_lossy(&output.stdout),String::from_utf8_lossy(&output.stderr));
        Ok(serde_json::from_slice(&output.stdout)?)
    };
    let name = "GetNatureFromPersonality";
    let nature = run("why",name,&["--kind","guarded-return"])?;
    let binding = &nature["observations"][0];
    assert_eq!(binding["receipt"]["method"],"ExactInductive","{nature}");
    assert_eq!(binding["postcondition"]["projection"]["method"],"ExactInductive");
    assert_ne!(binding["postcondition"]["claim"],binding["receipt"]["claim"]);
    assert_eq!(binding["required_guards"][0]["unsigned"],json!([4,4294967295u64]),"{binding}");
    assert_eq!(binding["entry_values"],json!([25]));
    assert_eq!(binding["discharge"],"proved");
    assert_eq!(binding["proof_scope"],"lifted_cfg_only");
    let random = run("why","ScrCmd_random",&["--kind","guarded-return"])?;
    let residual = &random["observations"][0];
    assert_eq!(residual["zero_possible"],json!([true]),"{random}");
    assert_eq!(residual["discharge"],"residual_required");
    assert_eq!(residual["complement"],"original_body");
    let check = run("check",name,&["--bounds","return:r0","--require-reachable"])?;
    let row = &check["observations"][0];
    assert_eq!(row["evidence_kind"],"inconclusive_open_cfg","{check}");
    assert!(row["outer"].is_null());
    assert_eq!(row["lifted_cfg"]["property"]["outer"]["unsigned"],json!([0,24]),"{row}");
    assert_eq!(row["status"],"unknown","{row}");
    assert_eq!(row["lifted_cfg"]["status"],"proved","{row}");
    assert_eq!(row["site_reachability"],"witnessed","{row}");
    assert_eq!(row["reachability_witness"]["provenance"],"original_body_replay","{row}");
    let mut mcp = Command::new(exe).args(["mcp","--real",checkout,"--project",package])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let mut stdin = mcp.stdin.take().ok_or("MCP stdin")?;
    for (id,(tool,args)) in [
        ("check",json!({"kind":"bounds","target":name,"query":"return:r0","require_reachable":true,"format":"json"})),
        ("explain_why",json!({"target":name,"kind":"guarded-return","format":"json"})),
        ("explain_why",json!({"target":"ScrCmd_random","kind":"guarded-return","format":"json"})),
    ].into_iter().enumerate() {
        writeln!(stdin,"{}",json!({"jsonrpc":"2.0","id":id+1,"method":"tools/call","params":{"name":tool,"arguments":args}}))?;
    }
    drop(stdin);
    let result=mcp.wait_with_output()?;
    assert!(result.status.success());
    let replies = String::from_utf8(result.stdout)?;
    assert_eq!(replies.lines().count(),3);
    for (line,expected) in replies.lines().zip([check,nature,random]) {
        let response:Value=serde_json::from_str(line)?;
        let tool:Value=serde_json::from_str(response["result"]["content"][0]["text"].as_str().ok_or_else(||response.to_string())?)?;
        let body:Value=serde_json::from_str(tool["output"].as_str().ok_or_else(||tool.to_string())?)?;
        assert_eq!(body,expected);
    }
    Ok(())
}
